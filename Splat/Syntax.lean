import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.String.Basic

/-!
# Row substrate: syntax and computation

`Base`/`Row`/`SplatElem`/`FieldDesc` (mutual), `SimpleRow` (nodup-carrying), `GEnv`, and the
core operations: `nubLabels`, `proj`, `mergeField`/`mergeSimple`, `normalize`, `evalRow`.

A `SimpleRow`'s `unknown` is a full `FieldDesc` — a requiredness together with a type — not a
bare type.  The requiredness at the unknown position is what lets the row lattice reach a
*bottom*: `{ ∅ ; .req .bot }` is uninhabited (every absent field is *required* at the empty
type ⊥, so no record satisfies it), whereas `{ ∅ ; .opt .bot }` is the empty row (every absent
field optional), the identity for `mergeSimple`.  Were `unknown` a bare type — implicitly
always optional — these two rows would coincide and the bottom row could not be expressed.
Accordingly `proj` returns the stored descriptor or `unknown` directly, and `mergeSimple`
merges the two `unknown` descriptors with `mergeField`.
-/

namespace Splat

abbrev Label    := String
abbrev RowParam := String

/-- Primitive base types (OCaml `Prim.t`). -/
inductive Prim : Type where
  | bool : Prim
  | nat  : Prim
deriving DecidableEq, Repr

/- -------------------------------------------------------------------------- -/
/- ## 1. Syntax                                                               -/
/- -------------------------------------------------------------------------- -/

/-
  Base, FieldDesc, Row, SplatElem are mutually recursive:
    Base uses Row (via `shape`)
    Row uses FieldDesc and SplatElem
    FieldDesc uses Base
    SplatElem uses FieldDesc and Base
-/
mutual
  /-- Base types (the OCaml `Base.t`, minus the inference-only `Flex`). -/
  inductive Base : Type where
    | top   : Base
    | bot   : Base
    | prim  : Prim → Base
    | union : Base → Base → Base
    | shape : Row → Base

  /-- Field descriptor.  `req`/`opt` is the requiredness (lower bound, `Req < Opt`); the
      carried `Base` is the type (upper bound). -/
  inductive FieldDesc : Type where
    | req : Base → FieldDesc   -- field that must be present
    | opt : Base → FieldDesc   -- field that may be absent

  /-- A row is either a simple row (known fields + an unknown-field descriptor) or a splat.
      The known fields are a raw assoc-list: the `Nodup` invariant cannot live on a nested
      inductive occurrence (kernel rejection), so it is carried by `SimpleRow` instead and
      re-established by `normalize`. -/
  inductive Row : Type where
    | simple : List (Label × FieldDesc) → FieldDesc → Row
    | splat  : List SplatElem → Row

  /-- A splat element is an inline simple row or a rigid row parameter (no flex: inference
      is out of scope). -/
  inductive SplatElem : Type where
    | simple : List (Label × FieldDesc) → FieldDesc → SplatElem
    | rigid  : RowParam → SplatElem
end

/-- A **simple row**: known fields, an `unknown` field descriptor, and a proof that the known
    field labels contain no duplicates. -/
structure SimpleRow where
  known   : List (Label × FieldDesc)
  unknown : FieldDesc
  nodup   : (known.map Prod.fst).Nodup

/-- A ground environment: maps each rigid row parameter to a concrete simple row. -/
abbrev GEnv := RowParam → SimpleRow

/- -------------------------------------------------------------------------- -/
/- ## 2. Duplicate-free key lists                                             -/
/- -------------------------------------------------------------------------- -/

/-- Keep the first occurrence of each label. -/
def nubLabels : List Label → List Label
  | []      => []
  | l :: ls => l :: (nubLabels ls).filter (· != l)

theorem mem_nubLabels {l : Label} : ∀ {xs}, l ∈ nubLabels xs ↔ l ∈ xs := by
  intro xs
  induction xs with
  | nil =>
    -- `nubLabels [] = []`, so both sides are `l ∈ []`.
    exact Iff.rfl
  | cons a as ih =>
    -- `nubLabels (a :: as) = a :: (nubLabels as).filter (· != a)` by definition.
    show l ∈ a :: (nubLabels as).filter (· != a) ↔ l ∈ a :: as
    -- Expand membership in both conses and in the filter, then fold the IH.
    rw [List.mem_cons, List.mem_cons, List.mem_filter, ih]
    -- Goal: `l = a ∨ (l ∈ as ∧ (l != a) = true)  ↔  l = a ∨ l ∈ as`.
    constructor
    case mp =>
      rintro (rfl | ⟨h, _⟩)
      case inl => exact Or.inl rfl
      case inr => exact Or.inr h
    case mpr =>
      rintro (rfl | h)
      case inl => exact Or.inl rfl
      case inr =>
        by_cases he : l = a
        case pos => exact Or.inl he
        case neg =>
          -- `l ≠ a` discharges the boolean side-condition `(l != a) = true`.
          exact Or.inr ⟨h, bne_iff_ne.mpr he⟩

theorem nubLabels_nodup : ∀ xs, (nubLabels xs).Nodup := by
  intro xs
  induction xs with
  | nil =>
    -- `nubLabels [] = []` is vacuously duplicate-free.
    exact List.nodup_nil
  | cons a as ih =>
    -- `nubLabels (a :: as) = a :: (nubLabels as).filter (· != a)`.
    show (a :: (nubLabels as).filter (· != a)).Nodup
    -- A cons is `Nodup` iff its head is absent from the tail and the tail is `Nodup`.
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih.filter _⟩
    -- Every element the filter keeps is `!= a`, so the head `a` cannot be among them.
    have hbne : (a != a) = true := (List.mem_filter.mp hmem).2
    rw [bne_self_eq_false] at hbne
    exact Bool.noConfusion hbne

/-- A key-preserving map leaves the key list unchanged. -/
theorem map_fst_eq (f : Label → Label × FieldDesc) (hf : ∀ l, (f l).1 = l) :
    ∀ keys : List Label, (keys.map f).map Prod.fst = keys := by
  intro keys
  induction keys with
  | nil => rfl
  | cons a as ih =>
    -- `(a :: as).map f = f a :: as.map f`; map `.1` over it; rewrite head by `hf` and tail by IH.
    rw [List.map_cons, List.map_cons, hf a, ih]

/- -------------------------------------------------------------------------- -/
/- ## 3. Projection and its characterisation lemmas                           -/
/- -------------------------------------------------------------------------- -/

/-- Project a simple row at a label.
    Returns the stored descriptor, or the `unknown` descriptor if the label is absent. -/
def proj (r : SimpleRow) (l : Label) : FieldDesc :=
  match r.known.lookup l with
  | some d => d
  | none   => r.unknown

-- Characterisation lemmas for the association-list representation.  With these, every
-- per-field projection proof reduces to membership / lookup reasoning.

/-- A label absent from the keys is absent from the association list. -/
theorem lookup_eq_none_keys {β} (xs : List (Label × β)) (l : Label)
    (h : l ∉ xs.map Prod.fst) : xs.lookup l = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    -- Split the hypothesis: `l` is neither the head key `a` nor in the tail keys.
    -- (`simp only` here also reduces `Prod.fst (a, b)` to `a`, which `rw` would leave stuck.)
    simp only [List.map_cons, List.mem_cons, not_or] at h
    -- `lookup` skips the head because `l == a` is `false`, then recurses on the tail.
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]
    exact ih h.2

/-- Looking up in a key-indexed map. -/
theorem lookup_map_pair (g : Label → FieldDesc) (l : Label) :
    ∀ keys : List Label,
      (keys.map (fun k => (k, g k))).lookup l = if l ∈ keys then some (g l) else none := by
  intro keys
  induction keys with
  | nil =>
    -- empty map: `lookup` is `none`, and `l ∈ []` is false so the `if` is `none` too
    rfl
  | cons a as ih =>
    -- map over the cons, then `lookup` on the resulting cons
    rw [List.map, List.lookup_cons]
    by_cases h : l = a
    case pos =>
      -- head matches: `l == a` is `true` and `l ∈ a :: as` holds, both sides give `some (g l)`
      subst h
      simp only [beq_self_eq_true, List.mem_cons, true_or, if_true]
    case neg =>
      -- head differs: `l == a` is `false` (skip head); `l ∈ a :: as` collapses to `l ∈ as`
      rw [beq_eq_false_iff_ne.mpr h]
      simp only [List.mem_cons, h, false_or, ih]

/-- If a label is absent from a row's keys, it projects to `unknown`. -/
theorem proj_not_mem (r : SimpleRow) (l : Label) (h : l ∉ r.known.map Prod.fst) :
    proj r l = r.unknown := by
  -- the label is absent, so `lookup` returns `none` and `proj` falls back to `unknown`
  unfold proj
  rw [lookup_eq_none_keys r.known l h]

/- -------------------------------------------------------------------------- -/
/- ## 4. Field and row merge                                                  -/
/- -------------------------------------------------------------------------- -/

/-- Rightmost-wins merge of two field descriptors (OCaml `merge_field_desc`).
    • Right `Req t`               → `Req t`            (right Req overrides everything)
    • Right `Opt t`, Left `Req u` → `Req (u ∪ t)`      (preserve required, union types)
    • Right `Opt t`, Left `Opt u` → `Opt (u ∪ t)`      (both optional, union types)    -/
def mergeField (left right : FieldDesc) : FieldDesc :=
  match right with
  | .req t => .req t
  | .opt t => match left with
    | .req u => .req (.union u t)
    | .opt u => .opt (.union u t)

/-- Rightmost-wins merge of two simple rows (OCaml `merge_row_simple`).

    The result's key list is the deduplicated union of both key lists, so the `Nodup`
    obligation is discharged directly from `nubLabels_nodup`.  Each key's descriptor is
    obtained by `mergeField`ing the two projections; absent labels project to the unknown
    descriptor, so this single formula is correct for every label.  The two `unknown`
    descriptors are merged the same way. -/
def mergeSimple (left right : SimpleRow) : SimpleRow :=
  let keys := nubLabels (left.known.map Prod.fst ++ right.known.map Prod.fst)
  { known   := keys.map (fun l => (l, mergeField (proj left l) (proj right l)))
    unknown := mergeField left.unknown right.unknown
    nodup   := by rw [map_fst_eq _ (fun l => rfl)]; exact nubLabels_nodup _ }

/-- The key structural theorem: `proj` distributes over `mergeSimple`. -/
theorem proj_mergeSimple (left right : SimpleRow) (l : Label) :
    proj (mergeSimple left right) l = mergeField (proj left l) (proj right l) := by
  -- unfold `proj` and `mergeSimple`, then look `l` up in the merged key-map
  unfold mergeSimple
  unfold proj
  rw [lookup_map_pair]
  by_cases h : l ∈ nubLabels (left.known.map Prod.fst ++ right.known.map Prod.fst)
  case pos =>
    -- `l` is a known key: its stored descriptor is exactly the merged field
    rw [if_pos h]
  case neg =>
    -- `l` is absent from both sides: each projection falls back to its `unknown`,
    -- and the merged `unknown` is `mergeField left.unknown right.unknown` (defeq closes it)
    rw [if_neg h]
    rw [mem_nubLabels, List.mem_append, not_or] at h
    rw [lookup_eq_none_keys left.known l h.1, lookup_eq_none_keys right.known l h.2]

/- -------------------------------------------------------------------------- -/
/- ## 5. Normalisation and row evaluation                                     -/
/- -------------------------------------------------------------------------- -/

/-- Turn a raw (possibly duplicate-keyed) field list into a duplicate-free `SimpleRow`,
    keeping the first occurrence of each label.  `proj` is preserved (see `proj_normalize`). -/
def normalize (fs : List (Label × FieldDesc)) (u : FieldDesc) : SimpleRow :=
  { known   := (nubLabels (fs.map Prod.fst)).map (fun l => (l, (fs.lookup l).getD u))
    unknown := u
    nodup   := by rw [map_fst_eq _ (fun l => rfl)]; exact nubLabels_nodup _ }

theorem proj_normalize (fs : List (Label × FieldDesc)) (u : FieldDesc) (l : Label) :
    proj (normalize fs u) l = match fs.lookup l with | some d => d | none => u := by
  -- unfold `proj` on the normalised row (whose keys are the deduped originals)
  show (match ((nubLabels (fs.map Prod.fst)).map
          (fun l => (l, (fs.lookup l).getD u))).lookup l with
        | some d => d | none => u) = _
  rw [lookup_map_pair]
  by_cases h : l ∈ fs.map Prod.fst
  case pos =>
    -- present key: dedup keeps it, and `(fs.lookup l).getD u` is the original `some` descriptor
    rw [if_pos (mem_nubLabels.mpr h)]; cases fs.lookup l <;> rfl
  case neg =>
    -- absent key: both the deduped lookup and the original lookup are `none`
    rw [if_neg (fun hc => h (mem_nubLabels.mp hc)), lookup_eq_none_keys fs l h]

/-- A `SimpleRow` round-trips (projection-wise) through its own syntax under `normalize`. -/
theorem proj_normalize_simplerow (r : SimpleRow) (l : Label) :
    proj (normalize r.known r.unknown) l = proj r l := by
  rw [proj_normalize]; rfl

/- -------------------------------------------------------------------------- -/
/- ## 6. Distinguished rows                                                   -/
/- -------------------------------------------------------------------------- -/

/-- The empty / merge-identity row: every absent field is optional at ⊥ (OCaml `Simple.empty`). -/
def emptyRow : SimpleRow := ⟨[], .opt .bot, List.nodup_nil⟩

/-- The bottom (uninhabited) row: every absent field is *required* at ⊥ (OCaml `Simple.bot`). -/
def botRow : SimpleRow := ⟨[], .req .bot, List.nodup_nil⟩

/-- The top row: every absent field is optional at ⊤ (OCaml `Simple.top`). -/
def topRow : SimpleRow := ⟨[], .opt .top, List.nodup_nil⟩

/- -------------------------------------------------------------------------- -/
/- ## 7. Row evaluation under a ground environment                            -/
/- -------------------------------------------------------------------------- -/

/-- Evaluate a single splat element under a ground environment. -/
def evalElem (ρ : GEnv) : SplatElem → SimpleRow
  | .simple fs u => normalize fs u
  | .rigid n     => ρ n

/-- Evaluate a splat under a ground environment (left fold — rightmost wins). -/
def evalSplat (ρ : GEnv) : List SplatElem → SimpleRow
  | []      => emptyRow
  | e :: es => es.foldl (fun acc e => mergeSimple acc (evalElem ρ e)) (evalElem ρ e)

/-- Evaluate any row under a ground environment. -/
def evalRow (ρ : GEnv) : Row → SimpleRow
  | .simple fs u  => normalize fs u
  | .splat  elems => evalSplat ρ elems

end Splat
