import Splat.Subrow.Decide

/-!
# The coupled topological corner enumeration

For *coupled* bounds — a parameter's bound row mentions other parameters — its field box
`fieldBoundsAt Γ g l α` depends on the assignment `g` at those other parameters, so the corner
enumeration must proceed in *topological order*: each parameter's box is computed under the corners
already chosen for the parameters its bounds depend on.

This file defines that topological dependency structure (`DependsOn`/`TopoSorted`/`BoundClosed`) and
the enumeration `coupledCornerAssigns` (mirroring the implementation's `corner_assignments`) — the
coupled counterpart of `cornerAssigns` (§37), whose box was fixed.  Per the design, the topological
order is supplied as a top-level faithfulness hypothesis (`TopoSorted`) rather than computed:
acyclicity guarantees such an order exists, and is assumed at the top exactly as the well-formedness
condition is.
-/

namespace Splat

/- ---------------------------------------------------------------------------------------------- -/
/- ## 41. The topological dependency structure and the coupled enumeration                         -/
/- ---------------------------------------------------------------------------------------------- -/

/-- Parameter `T`'s *bounds* mention `α`: `α` occurs (at spread position) in `T`'s lower- or
    upper-bound row.  This is the dependency that couples `T`'s field box to `α`'s field. -/
def DependsOn (Γ : TyParamEnv) (T α : Ty_param) : Prop :=
  ∃ b, Γ T = some b ∧ (rowMentions (rowOfBase b.lower) α ∨ rowMentions (rowOfBase b.upper) α)

/-- A parameter list is **topologically sorted** for `Γ` when each parameter's bound-dependencies all
    lie strictly earlier: the head `T` depends on nothing in `T :: rest` — neither itself nor any
    later parameter — recursively.  Processing the list front-to-back, every parameter's dependencies
    are therefore already assigned by the time it is reached. -/
def TopoSorted (Γ : TyParamEnv) : List Ty_param → Prop
  | []        => True
  | T :: rest => (∀ α, DependsOn Γ T α → α ∉ T :: rest) ∧ TopoSorted Γ rest

/-- A parameter list is **bound-closed** for `Γ` when it contains every parameter any of its members'
    bounds depend on — so the enumeration assigns a ground corner to each dependency (rather than
    falling back to a default), keeping the chosen boxes ρ-independent. -/
def BoundClosed (Γ : TyParamEnv) (Ts : List Ty_param) : Prop :=
  ∀ T ∈ Ts, ∀ α, DependsOn Γ T α → α ∈ Ts

variable [∀ a b : Base, Decidable (SubBase a b)]

/-- The **coupled corner enumeration** (mirrors the implementation's `corner_assignments`).  Walks the
    topologically-sorted `Ts` front-to-back, threading a field assignment `fa`: at each `T`, compute
    its field box `fieldBoundsAt Γ fa l T` *under the corners already chosen* (`fa`), branch over that
    box's `rigidCorners`, update `fa` at `T`, and recurse.  Unlike `cornerAssigns` (§37, fixed box),
    the box here shifts as earlier corners are chosen — the coupling. -/
def coupledCornerAssigns (Γ : TyParamEnv) (l : Option Label) :
    List Ty_param → (Ty_param → FieldDesc) → List (Ty_param → FieldDesc)
  | [],      fa => [fa]
  | T :: Ts, fa =>
      (rigidCorners (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2).flatMap
        (fun d => coupledCornerAssigns Γ l Ts (Function.update fa T d))

/- ---------------------------------------------------------------------------------------------- -/
/- ## 42. Requiredness invariance under base-only changes                                          -/
/- ---------------------------------------------------------------------------------------------- -/

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- `mergeField`'s output requiredness is the `or` of its inputs' — the base is irrelevant. -/
theorem mergeField_isReq (a b : FieldDesc) : (mergeField a b).isReq = (b.isReq || a.isReq) := by
  cases b with
  | req _ => rfl
  | opt _ => cases a <;> rfl

/- A row's per-label field requiredness depends on the assignment only through each parameter's
   requiredness (never its base): `mergeField`'s requiredness is base-blind (`mergeField_isReq`),
   every leaf requiredness is assignment-independent, and the spread-parameter arm reads `g α` only
   at `.isReq`.  Same mutual shape as the relevance block (§28). -/
omit [∀ a b : Base, Decidable (SubBase a b)] in
mutual
  theorem baseFieldAt_isReq_congr {g g' : Ty_param → FieldDesc}
      (h : ∀ α, (g α).isReq = (g' α).isReq) (l : Option Label) :
      ∀ b : Base, (baseFieldAt g l b).isReq = (baseFieldAt g' l b).isReq
    | .rigid β              => h β
    | .bot                  => rfl
    | .top                  => rfl
    | .prim _               => rfl
    | .union _ _            => rfl
    | .shape (.simple _ _)  => rfl
    | .shape (.splat es)    => splatFieldAt_isReq_congr h l es

  theorem elemFieldAt_isReq_congr {g g' : Ty_param → FieldDesc}
      (h : ∀ α, (g α).isReq = (g' α).isReq) (l : Option Label) :
      ∀ e : SplatElem, (elemFieldAt g l e).isReq = (elemFieldAt g' l e).isReq
    | .spread b => baseFieldAt_isReq_congr h l b

  theorem splatFieldAt_isReq_congr {g g' : Ty_param → FieldDesc}
      (h : ∀ α, (g α).isReq = (g' α).isReq) (l : Option Label) :
      ∀ es : List SplatElem, (splatFieldAt g l es).isReq = (splatFieldAt g' l es).isReq
    | []      => rfl
    | e :: es =>
        splatFoldAt_isReq_congr h l es (elemFieldAt g l e) (elemFieldAt g' l e)
          (elemFieldAt_isReq_congr h l e)

  theorem splatFoldAt_isReq_congr {g g' : Ty_param → FieldDesc}
      (h : ∀ α, (g α).isReq = (g' α).isReq) (l : Option Label) :
      ∀ (es : List SplatElem) (acc acc' : FieldDesc), acc.isReq = acc'.isReq →
        (splatFoldAt g l es acc).isReq = (splatFoldAt g' l es acc').isReq
    | [],      _,   _,    hacc => hacc
    | e :: es, acc, acc', hacc =>
        splatFoldAt_isReq_congr h l es (mergeField acc (elemFieldAt g l e))
          (mergeField acc' (elemFieldAt g' l e))
          (by rw [mergeField_isReq, mergeField_isReq, hacc, elemFieldAt_isReq_congr h l e])
end

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- **Requiredness invariance.**  Two assignments with the same per-parameter requiredness give a row
    the same per-label requiredness — so moving each parameter to a base-corner (keeping requiredness)
    leaves every box's requiredness interval fixed, even as its bases shift. -/
theorem rowFieldAt_isReq_congr {g g' : Ty_param → FieldDesc}
    (h : ∀ α, (g α).isReq = (g' α).isReq) (l : Option Label) (r : Row) :
    (rowFieldAt g l r).isReq = (rowFieldAt g' l r).isReq := by
  cases r with
  | simple _ _ => rfl
  | splat es   => exact splatFieldAt_isReq_congr h l es

/- ---------------------------------------------------------------------------------------------- -/
/- ## 43. Shifted-box corner membership                                                            -/
/- ---------------------------------------------------------------------------------------------- -/

/-- **Shifted-box corner membership.**  A tracked leaf is an enumerated corner after the box shifts to
    an earlier parameter's chosen corner.  With `c` in a box `[lo, hi]` and a *base-shifted* box
    `[lo', hi']` of the **same** requirednesses (`hreqlo`/`hreqhi` — guaranteed by §42, since the shift
    moves only bases) that is consistent (`lo'.base <: hi'.base`), the leaf `c.setBase lo'.base`
    (resp. `c.setBase hi'.base`) — keeping `c`'s requiredness, landing on the shifted endpoint base —
    is a corner of `[lo', hi']`.  `c`'s requiredness still fits because the req-interval is unchanged. -/
theorem setBase_mem_rigidCorners_shift {lo hi lo' hi' c : FieldDesc}
    (hc1 : SubField lo c) (hc2 : SubField c hi)
    (hreqlo : lo.isReq = lo'.isReq) (hreqhi : hi.isReq = hi'.isReq)
    (hcons : SubBase lo'.base hi'.base) :
    c.setBase lo'.base ∈ rigidCorners lo' hi' ∧ c.setBase hi'.base ∈ rigidCorners lo' hi' := by
  -- the leaf at base `b` (between the shifted bases) sits in the shifted box
  have key : ∀ b : Base, SubBase lo'.base b → SubBase b hi'.base →
      SubField lo' (c.setBase b) ∧ SubField (c.setBase b) hi' := by
    intro b hb1 hb2
    cases c with
    | req ct =>
      -- `lo <: .req ct` forces `lo` req, hence `lo'` req (`hreqlo`); `c.setBase b = .req b`
      cases hc1
      cases lo' with
      | opt _ => simp [FieldDesc.isReq] at hreqlo
      | req _ =>
        refine ⟨SubField.req_req hb1, ?_⟩
        cases hi' with
        | req _ => exact SubField.req_req hb2
        | opt _ => exact SubField.req_opt hb2
    | opt ct =>
      -- `.opt ct <: hi` forces `hi` opt, hence `hi'` opt (`hreqhi`); `c.setBase b = .opt b`
      cases hc2
      cases hi' with
      | req _ => simp [FieldDesc.isReq] at hreqhi
      | opt _ =>
        refine ⟨?_, SubField.opt_opt hb2⟩
        cases lo' with
        | req _ => exact SubField.req_opt hb1
        | opt _ => exact SubField.opt_opt hb1
  -- a leaf is a filtered candidate of `rigidCorners`
  refine ⟨?_, ?_⟩
  · rw [rigidCorners, List.mem_filter]
    refine ⟨?_, decide_eq_true (key lo'.base SubBase.refl hcons)⟩
    rcases FieldDesc.setBase_cases c lo'.base with h | h <;> rw [h] <;> simp
  · rw [rigidCorners, List.mem_filter]
    refine ⟨?_, decide_eq_true (key hi'.base hcons SubBase.refl)⟩
    rcases FieldDesc.setBase_cases c hi'.base with h | h <;> rw [h] <;> simp

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- The coupled box's requirednesses depend on the assignment only through each parameter's
    requiredness (§42 lifted to the bound rows).  So a base-only shift of the assignment leaves the
    box's requiredness interval fixed — exactly the `hreqlo`/`hreqhi` hypotheses of
    `setBase_mem_rigidCorners_shift` (§43). -/
theorem fieldBoundsAt_isReq_congr {g g' : Ty_param → FieldDesc}
    (h : ∀ α, (g α).isReq = (g' α).isReq) (Γ : TyParamEnv) (l : Option Label) (T : Ty_param) :
    (fieldBoundsAt Γ g l T).1.isReq = (fieldBoundsAt Γ g' l T).1.isReq ∧
    (fieldBoundsAt Γ g l T).2.isReq = (fieldBoundsAt Γ g' l T).2.isReq := by
  unfold fieldBoundsAt
  cases Γ T with
  | none   => exact ⟨rfl, rfl⟩
  | some b => exact ⟨rowFieldAt_isReq_congr h l (rowOfBase b.lower),
                     rowFieldAt_isReq_congr h l (rowOfBase b.upper)⟩

end Splat
