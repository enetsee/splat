import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.String.Basic

/-!
# Row substrate: syntax and computation

`Ty`/`Row`/`SpreadElem`/`FieldDesc` (mutual), `SimpleRow` (nodup-carrying), `GEnv`;
`nubLabels`, `proj`, `mergeField`/`mergeSimple`, `normalize`, `evalRow`.
-/

namespace Splat

abbrev Label    := String
abbrev RowParam := String

/- ------------------------------------------------------------------ -/
/- ## 1. Syntax                                                        -/
/- ------------------------------------------------------------------ -/

/-
  Ty, FieldDesc, Row, SpreadElem are mutually recursive:
    Ty uses Row (via `shape`)
    Row uses FieldDesc and SpreadElem
    FieldDesc uses Ty
    SpreadElem uses FieldDesc and Ty
-/
mutual
  inductive Ty : Type where
    | top   : Ty
    | bot   : Ty
    | nat   : Ty
    | bool  : Ty
    | union : Ty → Ty → Ty
    | shape : Row → Ty

  inductive FieldDesc : Type where
    | req : Ty → FieldDesc   -- field that must be present
    | opt : Ty → FieldDesc   -- field that may be absent

  /-- A row is either a simple row (known fields + unknown-field bound) or a spread. -/
  inductive Row : Type where
    | simple : List (Label × FieldDesc) → Ty → Row
    | spread : List SpreadElem → Row

  /-- Each element of a spread is either an inline simple row or a rigid row parameter. -/
  inductive SpreadElem : Type where
    | simpleElem : List (Label × FieldDesc) → Ty → SpreadElem
    | rowparam   : RowParam → SpreadElem
end

/-- A **simple row**: known fields, an `unknown` upper bound, and a proof that the known
    field labels contain no duplicates. -/
structure SimpleRow where
  fields  : List (Label × FieldDesc)
  unknown : Ty
  nodup   : (fields.map Prod.fst).Nodup

/-- A ground environment: maps each rigid row parameter to a concrete simple row. -/
abbrev GEnv := RowParam → SimpleRow

/- ------------------------------------------------------------------ -/
/- ## 2. Duplicate-free key lists                                      -/
/- ------------------------------------------------------------------ -/

/-- Keep the first occurrence of each label. -/
def nubLabels : List Label → List Label
  | []      => []
  | l :: ls => l :: (nubLabels ls).filter (· != l)

theorem mem_nubLabels {l : Label} : ∀ {xs}, l ∈ nubLabels xs ↔ l ∈ xs := by
  intro xs
  induction xs with
  | nil => simp [nubLabels]
  | cons a as ih =>
    simp only [nubLabels, List.mem_cons, List.mem_filter, ih]
    constructor
    · rintro (rfl | ⟨h, _⟩)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · by_cases he : l = a
        · exact Or.inl he
        · exact Or.inr ⟨h, by simp [bne, he]⟩

theorem nubLabels_nodup : ∀ xs, (nubLabels xs).Nodup := by
  intro xs
  induction xs with
  | nil => simp [nubLabels]
  | cons a as ih =>
    simp only [nubLabels, List.nodup_cons]
    exact ⟨by simp [List.mem_filter], ih.filter _⟩

/-- A key-preserving map leaves the key list unchanged. -/
theorem map_fst_eq (f : Label → Label × FieldDesc) (hf : ∀ l, (f l).1 = l) :
    ∀ keys : List Label, (keys.map f).map Prod.fst = keys := by
  intro keys
  induction keys with
  | nil => rfl
  | cons a as ih => simp [List.map, hf a, ih]

/- ------------------------------------------------------------------ -/
/- ## 3. Projection and its characterisation lemmas                   -/
/- ------------------------------------------------------------------ -/

/-- Project a simple row at a label.
    Returns the stored descriptor, or `Opt(unknown)` if the label is absent. -/
def proj (r : SimpleRow) (l : Label) : FieldDesc :=
  match r.fields.lookup l with
  | some d => d
  | none   => .opt r.unknown

-- Characterisation lemmas for the association-list representation.  With these, every
-- per-field projection proof reduces to membership / lookup reasoning.

/-- A label absent from the keys is absent from the association list. -/
theorem lookup_eq_none_keys {β} (xs : List (Label × β)) (l : Label)
    (h : l ∉ xs.map Prod.fst) : xs.lookup l = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]
    exact ih h.2

/-- Looking up in a key-indexed map. -/
theorem lookup_map_pair (g : Label → FieldDesc) (l : Label) :
    ∀ keys : List Label,
      (keys.map (fun k => (k, g k))).lookup l = if l ∈ keys then some (g l) else none := by
  intro keys
  induction keys with
  | nil => simp
  | cons a as ih =>
    rw [List.map, List.lookup_cons]
    by_cases h : l = a
    · subst h; simp
    · rw [beq_eq_false_iff_ne.mpr h]
      simp only [List.mem_cons, h, false_or, ih]

/-- If a label is absent from a row's keys, it projects to `Opt unknown`. -/
theorem proj_not_mem (r : SimpleRow) (l : Label) (h : l ∉ r.fields.map Prod.fst) :
    proj r l = .opt r.unknown := by
  simp [proj, lookup_eq_none_keys r.fields l h]

/- ------------------------------------------------------------------ -/
/- ## 4. Field and row merge                                           -/
/- ------------------------------------------------------------------ -/

/-- Rightmost-wins merge of two field descriptors.
    • Right `Req t`               → `Req t`            (right Req overrides everything)
    • Right `Opt t`, Left `Req u` → `Req (u ∪ t)`      (preserve required, union types)
    • Right `Opt t`, Left `Opt u` → `Opt (u ∪ t)`      (both optional, union types)    -/
def mergeField (left right : FieldDesc) : FieldDesc :=
  match right with
  | .req t => .req t
  | .opt t => match left with
    | .req u => .req (.union u t)
    | .opt u => .opt (.union u t)

/-- Rightmost-wins merge of two simple rows.

    The result's key list is the deduplicated union of both key lists, so the `Nodup`
    obligation is discharged directly from `nubLabels_nodup`.  Each key's descriptor is
    obtained by `mergeField`ing the two projections; absent labels project to the unknown
    bound, so this single formula is correct for every label. -/
def mergeSimple (left right : SimpleRow) : SimpleRow :=
  let keys := nubLabels (left.fields.map Prod.fst ++ right.fields.map Prod.fst)
  { fields  := keys.map (fun l => (l, mergeField (proj left l) (proj right l)))
    unknown := .union left.unknown right.unknown
    nodup   := by rw [map_fst_eq _ (fun l => rfl)]; exact nubLabels_nodup _ }

/-- The key structural theorem: `proj` distributes over `mergeSimple`. -/
theorem proj_mergeSimple (left right : SimpleRow) (l : Label) :
    proj (mergeSimple left right) l = mergeField (proj left l) (proj right l) := by
  simp only [proj, mergeSimple]
  rw [lookup_map_pair]
  by_cases h : l ∈ nubLabels (left.fields.map Prod.fst ++ right.fields.map Prod.fst)
  · rw [if_pos h]
  · rw [if_neg h]
    rw [mem_nubLabels, List.mem_append, not_or] at h
    rw [lookup_eq_none_keys left.fields l h.1, lookup_eq_none_keys right.fields l h.2]
    rfl

/- ------------------------------------------------------------------ -/
/- ## 5. Normalisation and row evaluation                             -/
/- ------------------------------------------------------------------ -/

/-- Turn a raw (possibly duplicate-keyed) field list into a duplicate-free `SimpleRow`,
    keeping the first occurrence of each label.  `proj` is preserved (see `proj_normalize`). -/
def normalize (fs : List (Label × FieldDesc)) (u : Ty) : SimpleRow :=
  { fields  := (nubLabels (fs.map Prod.fst)).map (fun l => (l, (fs.lookup l).getD (.opt u)))
    unknown := u
    nodup   := by rw [map_fst_eq _ (fun l => rfl)]; exact nubLabels_nodup _ }

theorem proj_normalize (fs : List (Label × FieldDesc)) (u : Ty) (l : Label) :
    proj (normalize fs u) l = match fs.lookup l with | some d => d | none => .opt u := by
  show (match ((nubLabels (fs.map Prod.fst)).map
          (fun l => (l, (fs.lookup l).getD (.opt u)))).lookup l with
        | some d => d | none => .opt u) = _
  rw [lookup_map_pair]
  by_cases h : l ∈ fs.map Prod.fst
  · rw [if_pos (mem_nubLabels.mpr h)]; cases fs.lookup l <;> rfl
  · rw [if_neg (fun hc => h (mem_nubLabels.mp hc)), lookup_eq_none_keys fs l h]

/-- A `SimpleRow` round-trips (projection-wise) through its own syntax under `normalize`. -/
theorem proj_normalize_simplerow (r : SimpleRow) (l : Label) :
    proj (normalize r.fields r.unknown) l = proj r l := by
  rw [proj_normalize]; rfl

/-- Evaluate a single spread element under a ground environment. -/
def evalElem (ρ : GEnv) : SpreadElem → SimpleRow
  | .simpleElem fs u => normalize fs u
  | .rowparam n      => ρ n

/-- The closed empty row (bottom). -/
def emptyRow : SimpleRow := ⟨[], .bot, by simp⟩

/-- Evaluate a spread under a ground environment (left fold — rightmost wins). -/
def evalSpread (ρ : GEnv) : List SpreadElem → SimpleRow
  | []      => emptyRow
  | e :: es => es.foldl (fun acc e => mergeSimple acc (evalElem ρ e)) (evalElem ρ e)

/-- Evaluate any row under a ground environment. -/
def evalRow (ρ : GEnv) : Row → SimpleRow
  | .simple fs u  => normalize fs u
  | .spread elems => evalSpread ρ elems

/- ------------------------------------------------------------------ -/

end Splat
