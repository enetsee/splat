import Splat.Subtyping

/-!
# Bound environments and semantic subrow

`Env`/`Compatible`/`SemSubRow`, plus the concrete spread worked-examples.
-/

namespace Splat

/- ## 8. Concrete rows and key theorems                              -/
/- ------------------------------------------------------------------ -/

/-- `{x : Nat}` as a closed simple row (unknown = Bot). -/
def xNatRow : SimpleRow := normalize [("x", .req .nat)] .bot
/-- `{x : Top}` as a closed simple row. -/
def xTopRow : SimpleRow := normalize [("x", .req .top)] .bot
/-- `{?x : Bot}` — x optional with type Bot. -/
def xBotOptRow : SimpleRow := normalize [("x", .opt .bot)] .bot
/-- `{?x : Bot, ...:Top}` — x optional at Bot, all other fields optionally at Top. -/
def xBotOptTopRow : SimpleRow := normalize [("x", .opt .bot)] .top
/-- `{x : Nat ∪ u}`. -/
def xUnionRow (u : Ty) : SimpleRow := normalize [("x", .req (.union .nat u))] .bot

theorem proj_xNatRow_x : proj xNatRow "x" = .req .nat := by rw [xNatRow, proj_normalize]; rfl
theorem proj_xTopRow_x : proj xTopRow "x" = .req .top := by rw [xTopRow, proj_normalize]; rfl
theorem proj_xBotOptRow_x : proj xBotOptRow "x" = .opt .bot := by rw [xBotOptRow, proj_normalize]; rfl
theorem proj_xBotOptTopRow_x : proj xBotOptTopRow "x" = .opt .bot := by
  rw [xBotOptTopRow, proj_normalize]; rfl
theorem proj_xUnionRow_x (u : Ty) : proj (xUnionRow u) "x" = .req (.union .nat u) := by
  rw [xUnionRow, proj_normalize]; rfl

theorem proj_xNatRow_ne {l : Label} (h : l ≠ "x") : proj xNatRow l = .opt .bot := by
  rw [xNatRow, proj_normalize, List.lookup_cons, beq_eq_false_iff_ne.mpr h]; rfl
theorem proj_xTopRow_ne {l : Label} (h : l ≠ "x") : proj xTopRow l = .opt .bot := by
  rw [xTopRow, proj_normalize, List.lookup_cons, beq_eq_false_iff_ne.mpr h]; rfl
theorem proj_xBotOptTopRow_ne {l : Label} (h : l ≠ "x") : proj xBotOptTopRow l = .opt .top := by
  rw [xBotOptTopRow, proj_normalize, List.lookup_cons, beq_eq_false_iff_ne.mpr h]; rfl
theorem proj_xUnionRow_ne (u : Ty) {l : Label} (h : l ≠ "x") : proj (xUnionRow u) l = .opt .bot := by
  rw [xUnionRow, proj_normalize, List.lookup_cons, beq_eq_false_iff_ne.mpr h]; rfl

/-- `| {x:Nat}, T |` — T overrides `{x:Nat}` (rightmost wins). -/
def spreadLeft : Row := .spread [.simpleElem [("x", .req .nat)] .bot, .rowparam "T"]
/-- `| T, {x:Top} |`. -/
def spreadRight : Row := .spread [.rowparam "T", .simpleElem [("x", .req .top)] .bot]
/-- `| T, {x:Nat} |`. -/
def spreadRightNat : Row := .spread [.rowparam "T", .simpleElem [("x", .req .nat)] .bot]
/-- `| T, {x: Nat ∪ u} |`. -/
def spreadRightUnion (u : Ty) : Row :=
  .spread [.rowparam "T", .simpleElem [("x", .req (.union .nat u))] .bot]

theorem evalRow_spreadLeft (ρ : GEnv) :
    evalRow ρ spreadLeft = mergeSimple xNatRow (ρ "T") := rfl
theorem evalRow_spreadRight (ρ : GEnv) :
    evalRow ρ spreadRight = mergeSimple (ρ "T") xTopRow := rfl
theorem evalRow_spreadRightNat (ρ : GEnv) :
    evalRow ρ spreadRightNat = mergeSimple (ρ "T") xNatRow := rfl
theorem evalRow_spreadRightUnion (ρ : GEnv) (u : Ty) :
    evalRow ρ (spreadRightUnion u) = mergeSimple (ρ "T") (xUnionRow u) := rfl

/-- `mergeField d (Req Top) = Req Top` for any `d`. -/
theorem mergeField_reqTop_right (d : FieldDesc) : mergeField d (.req .top) = .req .top := by
  simp [mergeField]

/-- `mergeField (Opt Bot) d ≤ mergeField d (Opt Bot)` for any `d`. -/
theorem subField_optBot_swap (d : FieldDesc) :
    SubField (mergeField (.opt .bot) d) (mergeField d (.opt .bot)) := by
  match d with
  | .req t =>
    simp only [mergeField]; exact SubField.req_req _ _ (SubTy.union_left _ _)
  | .opt t =>
    simp only [mergeField]; exact SubField.opt_opt _ _ (SubTy.union_comm _ _)

/- ────────────────────────────────────────────────────────────────────
    Theorem: `|{x:Nat}, T| ≤ |T, {x:Top}|` for **any** T (no bounds).
    ──────────────────────────────────────────────────────────────────── -/
theorem spread_sub_any_T (ρ : GEnv) :
    SubField_row (evalRow ρ spreadLeft) (evalRow ρ spreadRight) := by
  rw [evalRow_spreadLeft, evalRow_spreadRight]
  apply SubField_row.mk
  intro l
  rw [proj_mergeSimple, proj_mergeSimple]
  by_cases hl : l = "x"
  · subst hl
    rw [proj_xTopRow_x, mergeField_reqTop_right, proj_xNatRow_x]
    cases proj (ρ "T") "x" with
    | req t => exact SubField.req_req _ _ (SubTy.top _)
    | opt t => exact SubField.req_req _ _ (SubTy.top _)
  · rw [proj_xNatRow_ne hl, proj_xTopRow_ne hl]
    exact subField_optBot_swap (proj (ρ "T") l)

/-- A bound environment maps each row parameter to a (lower, upper) bound pair.
    The bounds are **rows** and may themselves mention other row parameters (as in
    F-sub-style bounded quantification, e.g. `|| <: T1 <: |T2|`); they are resolved
    against the concrete `ρ` via `evalRow` in `Compatible`.  Because `ρ` is ground
    (`RowParam → SimpleRow`), this resolution always terminates. -/
structure Env where
  params : List (RowParam × Row × Row)

/-- Look up the bounds for a row parameter. -/
def Env.lookup (Γ : Env) (n : RowParam) : Option (Row × Row) :=
  Γ.params.lookup n

/-- `ρ` is compatible with `Γ` when `⟦Γ(T).lb⟧ρ ≤ ρ(T) ≤ ⟦Γ(T).ub⟧ρ` for every parameter.
    The bound rows are evaluated under `ρ`, so a bound that references another parameter
    `T'` resolves to that parameter's concrete instantiation `ρ T'`. -/
def Compatible (ρ : GEnv) (Γ : Env) : Prop :=
  ∀ n lb ub, Γ.lookup n = some (lb, ub) →
    SubField_row (evalRow ρ lb) (ρ n) ∧ SubField_row (ρ n) (evalRow ρ ub)

/-- Semantic subrow: `r ≤ s` in `Γ` iff it holds for every compatible ground environment. -/
def SemSubRow (r s : Row) (Γ : Env) : Prop :=
  ∀ ρ, Compatible ρ Γ → SubField_row (evalRow ρ r) (evalRow ρ s)

theorem spread_sub_any_T_sem : SemSubRow spreadLeft spreadRight { params := [] } :=
  fun ρ _ => spread_sub_any_T ρ

/- ────────────────────────────────────────────────────────────────────
    General Theorem: `|{x:Nat}, T| ≤ |T, {x: Nat ∪ u}|`
    Hypothesis: `SubField (proj (ρ "T") "x") (.opt u)`.
    ──────────────────────────────────────────────────────────────────── -/
theorem spread_sub_general (ρ : GEnv) (u : Ty)
    (h_x : SubField (proj (ρ "T") "x") (.opt u)) :
    SubField_row (evalRow ρ spreadLeft) (evalRow ρ (spreadRightUnion u)) := by
  rw [evalRow_spreadLeft, evalRow_spreadRightUnion]
  apply SubField_row.mk
  intro l
  rw [proj_mergeSimple, proj_mergeSimple]
  by_cases hl : l = "x"
  · subst hl
    rw [proj_xNatRow_x, proj_xUnionRow_x u]
    simp only [mergeField]
    match h : proj (ρ "T") "x", h_x with
    | .req t, SubField.req_opt _ _ ht =>
      exact SubField.req_req _ _ (.trans _ _ _ ht (.union_right _ _))
    | .opt t, SubField.opt_opt _ _ ht =>
      exact SubField.req_req _ _ (.union_sub _ _ _
        (.union_left _ _) (.trans _ _ _ ht (.union_right _ _)))
  · rw [proj_xNatRow_ne hl, proj_xUnionRow_ne u hl]
    exact subField_optBot_swap (proj (ρ "T") l)

/-- Any field descriptor is a subfield of `Opt Top`. -/
theorem subField_le_optTop (d : FieldDesc) : SubField d (.opt .top) := by
  match d with
  | .req t => exact SubField.req_opt _ _ (SubTy.top _)
  | .opt t => exact SubField.opt_opt _ _ (SubTy.top _)

/-- `{x: Nat ∪ Top}` is a subrow of `{x: Top}`. -/
theorem xUnionTop_le_xTopRow : SubField_row (xUnionRow .top) xTopRow := by
  apply SubField_row.mk; intro l
  by_cases hl : l = "x"
  · subst hl
    rw [proj_xUnionRow_x, proj_xTopRow_x]
    exact SubField.req_req _ _ (.union_sub _ _ _ (.top _) (.top _))
  · rw [proj_xUnionRow_ne .top hl, proj_xTopRow_ne hl]; exact subField_refl _

/-- `{x: Nat ∪ Bot}` is a subrow of `{x: Nat}`. -/
theorem xUnionBot_le_xNatRow : SubField_row (xUnionRow .bot) xNatRow := by
  apply SubField_row.mk; intro l
  by_cases hl : l = "x"
  · subst hl
    rw [proj_xUnionRow_x, proj_xNatRow_x]
    exact SubField.req_req _ _ (.union_sub _ _ _ (.refl _) (.bot _))
  · rw [proj_xUnionRow_ne .bot hl, proj_xNatRow_ne hl]; exact subField_refl _

/-- `spread_sub_any_T` as a corollary of `spread_sub_general` with `u = Top`. -/
theorem spread_sub_any_T_via_general (ρ : GEnv) :
    SubField_row (evalRow ρ spreadLeft) (evalRow ρ spreadRight) := by
  have step1 := spread_sub_general ρ .top (subField_le_optTop _)
  have step2 : SubField_row (evalRow ρ (spreadRightUnion .top)) (evalRow ρ spreadRight) := by
    rw [evalRow_spreadRightUnion, evalRow_spreadRight]
    exact mergeSimple_mono (SubField_row.refl _) xUnionTop_le_xTopRow
  exact step1.trans step2

/-- Lower bound row `{?x:Bot}` and upper bound row `{?x:Bot, ...:Top}` (as `Row`s). -/
def xBotOptRowB    : Row := .simple [("x", .opt .bot)] .bot
def xBotOptTopRowB : Row := .simple [("x", .opt .bot)] .top

/-- Environment bounding T between `{?x:Bot}` and `{?x:Bot, ...:Top}`. -/
def xBotEnv : Env := { params := [("T", xBotOptRowB, xBotOptTopRowB)] }

/-- `spread_sub_xbot` as a corollary of `spread_sub_general` with `u = Bot`. -/
theorem spread_sub_xbot_via_general (ρ : GEnv) (hc : Compatible ρ xBotEnv) :
    SubField_row (evalRow ρ spreadLeft) (evalRow ρ spreadRightNat) := by
  obtain ⟨_, hub⟩ := hc "T" xBotOptRowB xBotOptTopRowB (by simp [xBotEnv, Env.lookup])
  have hx : proj (evalRow ρ xBotOptTopRowB) "x" = .opt .bot := by
    show proj (normalize [("x", .opt .bot)] .top) "x" = .opt .bot
    rw [proj_normalize]; rfl
  have h_x : SubField (proj (ρ "T") "x") (.opt .bot) := by
    have := hub.at "x"; rwa [hx] at this
  have step1 := spread_sub_general ρ .bot h_x
  have step2 : SubField_row (evalRow ρ (spreadRightUnion .bot)) (evalRow ρ spreadRightNat) := by
    rw [evalRow_spreadRightUnion, evalRow_spreadRightNat]
    exact mergeSimple_mono (SubField_row.refl _) xUnionBot_le_xNatRow
  exact step1.trans step2

theorem spread_sub_xbot_sem : SemSubRow spreadLeft spreadRightNat xBotEnv :=
  fun ρ hc => spread_sub_xbot_via_general ρ hc

/- ------------------------------------------------------------------ -/

end Splat
