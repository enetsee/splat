import Splat.Subtype.Decide
import Splat.Env

/-!
# Subrow reductions and symbolic projection

Per-label decoupling of spread evaluation, `subField_row_iff`, decidability of the row
relations, the symbolic projection `rowFieldAt` (+ `_eval`/`_mono`/relevance), and the
`SemSubRow ⟺ per-label` interface.
-/

namespace Splat

/-! ## Stage 1 — per-label decoupling of the spread evaluation -/

/-- `proj` distributes over the `mergeSimple` left-fold.  Direct consequence of
    `proj_mergeSimple` by induction on the element list. -/
theorem proj_foldl_mergeSimple (ρ : GEnv) (l : Label) :
    ∀ (es : List SpreadElem) (init : SimpleRow),
      proj (es.foldl (fun acc e => mergeSimple acc (evalElem ρ e)) init) l
        = es.foldl (fun acc e => mergeField acc (proj (evalElem ρ e) l)) (proj init l) := by
  intro es
  induction es with
  | nil => intro init; rfl
  | cons e es ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih (mergeSimple init (evalElem ρ e)), proj_mergeSimple]

/-- Per-label projection of an evaluated non-empty spread: the field-level merge-fold
    of the elements' projections.  (Empty spread projects to `opt ⊥` everywhere.) -/
theorem proj_evalRow_spread_cons (ρ : GEnv) (l : Label) (e : SpreadElem)
    (es : List SpreadElem) :
    proj (evalRow ρ (.spread (e :: es))) l
      = es.foldl (fun acc e => mergeField acc (proj (evalElem ρ e) l))
          (proj (evalElem ρ e) l) := by
  show proj (evalSpread ρ (e :: es)) l = _
  simp only [evalSpread]
  exact proj_foldl_mergeSimple ρ l es (evalElem ρ e)

theorem proj_evalRow_spread_nil (ρ : GEnv) (l : Label) :
    proj (evalRow ρ (.spread [])) l = .opt .bot := rfl

/-! ## Stage 2b — the row relations are decidable *given* `Decidable (SubTy)`

`SubField` and `SubField_row` are decidable as soon as `SubTy` is (`SubField_row`
via the finite reduction `subField_row_iff`).  This isolates the single remaining
nucleus, `Decidable (SubTy t u)` (Stage 2c) — harder because `SubTy` carries explicit
`refl`/`trans`, so a syntax-directed checker is complete only if reflexivity and
transitivity are admissible. -/

section
variable [∀ t u, Decidable (SubTy t u)]

instance instDecidableSubField : ∀ d e, Decidable (SubField d e)
  | .req t, .req u =>
    decidable_of_iff (SubTy t u) ⟨(SubField.req_req _ _ ·), fun h => by cases h; assumption⟩
  | .req t, .opt u =>
    decidable_of_iff (SubTy t u) ⟨(SubField.req_opt _ _ ·), fun h => by cases h; assumption⟩
  | .opt t, .opt u =>
    decidable_of_iff (SubTy t u) ⟨(SubField.opt_opt _ _ ·), fun h => by cases h; assumption⟩
  | .opt _, .req _ => isFalse (fun h => by cases h)

instance instDecidableSubFieldRow (r s : SimpleRow) : Decidable (SubField_row r s) :=
  decidable_of_iff _ (subField_row_iff r s).symm

end

/-! ## Stage 3 — spread subrow under rigid parameters

The semantic obligation `SemSubRow r s Γ` decouples per-label (Stage 1).  At a label
`l`, a spread row projects to a `mergeField`-fold of its elements' fields; a rigid `T`
contributes its own field `proj (ρ T) l`, which `Compatible` confines to the interval
`[proj ⟦lb_T⟧ρ l, proj ⟦ub_T⟧ρ l]`.  To analyse the rigids' fields *independently* of
the concrete `ρ`, we project symbolically under an assignment `g : RowParam → FieldDesc`
of a field to each rigid, and connect it back to `evalRow` via `rowFieldAt_eval`. -/

/-- Field contributed by one spread element at `l`, under a symbolic rigid-assignment. -/
def elemFieldAt (g : RowParam → FieldDesc) (l : Label) : SpreadElem → FieldDesc
  | .simpleElem fs u => proj (normalize fs u) l
  | .rowparam n => g n

/-- Field of a spread at `l` under a symbolic rigid-assignment (the `mergeField`-fold). -/
def spreadFieldAt (g : RowParam → FieldDesc) (l : Label) : List SpreadElem → FieldDesc
  | [] => .opt .bot
  | e :: es => es.foldl (fun acc e => mergeField acc (elemFieldAt g l e)) (elemFieldAt g l e)

/-- Field of a row at `l` under a symbolic rigid-assignment. -/
def rowFieldAt (g : RowParam → FieldDesc) (l : Label) : Row → FieldDesc
  | .simple fs u => proj (normalize fs u) l
  | .spread elems => spreadFieldAt g l elems

theorem elemFieldAt_eval (ρ : GEnv) (l : Label) (e : SpreadElem) :
    elemFieldAt (fun n => proj (ρ n) l) l e = proj (evalElem ρ e) l := by
  cases e <;> rfl

theorem elemFieldAt_congr {g g' : RowParam → FieldDesc} {l : Label} {e : SpreadElem}
    (h : ∀ n, e = .rowparam n → g n = g' n) : elemFieldAt g l e = elemFieldAt g' l e := by
  cases e with
  | simpleElem _ _ => rfl
  | rowparam n => exact h n rfl

theorem foldl_elemFieldAt_congr {g g' : RowParam → FieldDesc} {l : Label} :
    ∀ (es : List SpreadElem) (i : FieldDesc), (∀ n, (.rowparam n) ∈ es → g n = g' n) →
      es.foldl (fun acc e => mergeField acc (elemFieldAt g l e)) i
        = es.foldl (fun acc e => mergeField acc (elemFieldAt g' l e)) i
  | [], _, _ => rfl
  | e :: es, i, h => by
    simp only [List.foldl_cons]
    rw [elemFieldAt_congr (fun n he => h n (he ▸ List.mem_cons_self))]
    exact foldl_elemFieldAt_congr es _ (fun n hn => h n (List.mem_cons_of_mem _ hn))

/-- **Relevance:** `rowFieldAt` depends only on the assignment at the rigids occurring in
    the row.  This is what lets the corner check be `ρ`-independent. -/
theorem rowFieldAt_congr {g g' : RowParam → FieldDesc} {l : Label} :
    ∀ (r : Row), (∀ n es, r = .spread es → (.rowparam n) ∈ es → g n = g' n) →
      rowFieldAt g l r = rowFieldAt g' l r
  | .simple _ _, _ => rfl
  | .spread es, h => by
    cases es with
    | nil => rfl
    | cons e es' =>
      show es'.foldl (fun acc e => mergeField acc (elemFieldAt g l e)) (elemFieldAt g l e)
        = es'.foldl (fun acc e => mergeField acc (elemFieldAt g' l e)) (elemFieldAt g' l e)
      rw [elemFieldAt_congr (fun n he => h n (e :: es') rfl (he ▸ List.mem_cons_self))]
      exact foldl_elemFieldAt_congr es' _ (fun n hn => h n (e :: es') rfl (List.mem_cons_of_mem _ hn))

/-- **Connecting lemma:** symbolic projection under the assignment `T ↦ proj (ρ T) l`
    is the concrete projection of `⟦r⟧ρ` at `l`. -/
theorem rowFieldAt_eval (ρ : GEnv) (l : Label) (r : Row) :
    rowFieldAt (fun n => proj (ρ n) l) l r = proj (evalRow ρ r) l := by
  cases r with
  | simple fs u => rfl
  | spread elems =>
    cases elems with
    | nil => rfl
    | cons e es =>
      rw [proj_evalRow_spread_cons]
      simp only [rowFieldAt, spreadFieldAt, elemFieldAt_eval]

theorem elemFieldAt_mono {g g' : RowParam → FieldDesc} (h : ∀ n, SubField (g n) (g' n))
    (l : Label) : ∀ e, SubField (elemFieldAt g l e) (elemFieldAt g' l e)
  | .simpleElem _ _ => subField_refl _
  | .rowparam n => h n

theorem spreadFieldAt_mono {g g' : RowParam → FieldDesc} (h : ∀ n, SubField (g n) (g' n))
    (l : Label) : ∀ elems, SubField (spreadFieldAt g l elems) (spreadFieldAt g' l elems)
  | [] => subField_refl _
  | e :: es =>
    foldl_mergeField_mono (elemFieldAt g l) (elemFieldAt g' l)
      (fun e => elemFieldAt_mono h l e) es (elemFieldAt_mono h l e)

/-- **Symbolic projection is monotone in the rigid-assignment.**  The engine of the
    corner reduction: at `l`, the row's field depends monotonically on each rigid's field. -/
theorem rowFieldAt_mono {g g' : RowParam → FieldDesc} (h : ∀ n, SubField (g n) (g' n))
    (l : Label) : ∀ r, SubField (rowFieldAt g l r) (rowFieldAt g' l r)
  | .simple _ _ => subField_refl _
  | .spread elems => spreadFieldAt_mono h l elems

/-! ### Stage 3 — interface: `SemSubRow` ⟺ per-label symbolic obligation

These reduce the (per-`ρ`, per-label) semantic obligation to a statement about the
symbolic projection under the assignment `T ↦ proj (ρ T) l`, and confine each rigid's
field to its `Compatible`-given interval.  What remains (the hard core) is the
*corner-determinacy* step: at a label, the symbolic obligation over the whole interval
box follows from the finitely many corners (req/opt × type-lo/type-hi), via
`rowFieldAt_mono`. -/

/-- **Soundness frame:** to prove `SemSubRow` it suffices to discharge the per-label
    symbolic obligation under the actual environment's assignment. -/
theorem semSubRow_of_fieldAt {r s : Row} {Γ : Env}
    (H : ∀ ρ, Compatible ρ Γ → ∀ l,
      SubField (rowFieldAt (fun n => proj (ρ n) l) l r)
               (rowFieldAt (fun n => proj (ρ n) l) l s)) :
    SemSubRow r s Γ := by
  intro ρ hc
  apply SubField_row.mk
  intro l
  rw [← rowFieldAt_eval ρ l r, ← rowFieldAt_eval ρ l s]
  exact H ρ hc l

/-- **Completeness frame:** `SemSubRow` yields the per-label symbolic obligation under
    every compatible environment's assignment. -/
theorem fieldAt_of_semSubRow {r s : Row} {Γ : Env} (h : SemSubRow r s Γ)
    (ρ : GEnv) (hc : Compatible ρ Γ) (l : Label) :
    SubField (rowFieldAt (fun n => proj (ρ n) l) l r)
             (rowFieldAt (fun n => proj (ρ n) l) l s) := by
  rw [rowFieldAt_eval, rowFieldAt_eval]; exact (h ρ hc).at l

/-- **Box membership:** `Compatible` confines each rigid's field at `l` to the interval
    `[proj ⟦lb⟧ρ l, proj ⟦ub⟧ρ l]` given by its bounds. -/
theorem compatible_proj {ρ : GEnv} {Γ : Env} (hc : Compatible ρ Γ)
    {n : RowParam} {lb ub : Row} (he : Γ.lookup n = some (lb, ub)) (l : Label) :
    SubField (proj (evalRow ρ lb) l) (proj (ρ n) l)
      ∧ SubField (proj (ρ n) l) (proj (evalRow ρ ub) l) :=
  ⟨(hc n lb ub he).1.at l, (hc n lb ub he).2.at l⟩


end Splat
