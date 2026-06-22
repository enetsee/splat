import Splat.Subrow.Corner

/-!
# Coupled corner reduction — the `GCmb` combinator

For the GENERAL (interdependent-bounds) soundness direction, peeling a rigid `S` that also
occurs inside another rigid `T`'s *pinned* field value runs into a slot of the form
"fixed requiredness, type affine in `S`'s field" — which `FCmb.aff` cannot represent (its
`req`-input branch always outputs `req`, coupling output requiredness to the input).

`GCmb` removes that coupling: it is a pair of **independent** input-requiredness branches
(`LFun`), each a "linear field function" `t ↦ (req/opt) (pre ∪ t)` (or the constant `pre`).
Because requiredness is fixed *within* a branch, the corner reduction is purely type-level
and the `∪`-cancellation collapses to plain monotonicity — *simpler* than `FCmb`'s.

This file builds the combinator and its corner reduction (the reusable core).  Wiring the
*extraction* (every coupled `rowFieldAt` is a `GCmb`) into a general `subrow_corner_sound`
is the remaining step.
-/

namespace Splat

/-- A **linear field function**: one input-requiredness branch of a `GCmb`.  Sends an input
    type `t` to a field of FIXED requiredness `q` whose type is `pre ∪ t` (when `usesT`) or
    the constant `pre`. -/
structure LFun where
  q : Bool       -- output requiredness (true = req)
  pre : Ty       -- prefix type
  usesT : Bool   -- whether the output type unions in the input type

/-- The output type of an `LFun` at input type `t`. -/
def LFun.tyAt (f : LFun) (t : Ty) : Ty :=
  match f.usesT with
  | true => Ty.union f.pre t
  | false => f.pre

/-- Evaluate an `LFun` at an input type. -/
def LFun.eval (f : LFun) (t : Ty) : FieldDesc :=
  match f.q with
  | true => .req (f.tyAt t)
  | false => .opt (f.tyAt t)

theorem LFun.eval_ty (f : LFun) (t : Ty) : (f.eval t).ty = f.tyAt t := by
  obtain ⟨q, pre, ut⟩ := f; cases q <;> rfl

/-- An `LFun` is monotone in its input type. -/
theorem LFun.mono (f : LFun) {t t' : Ty} (h : SubTy t t') :
    SubField (f.eval t) (f.eval t') := by
  obtain ⟨q, pre, ut⟩ := f
  have hty : SubTy (LFun.tyAt ⟨q, pre, ut⟩ t) (LFun.tyAt ⟨q, pre, ut⟩ t') := by
    cases ut <;> simp only [LFun.tyAt]
    · exact SubTy.refl _
    · exact SubTy.union_sub _ _ _ (SubTy.union_left _ _)
        (SubTy.trans _ _ _ h (SubTy.union_right _ _))
  cases q <;> simp only [LFun.eval]
  · exact SubField.opt_opt _ _ hty
  · exact SubField.req_req _ _ hty

/-- **Type-level corner core.**  The affine-or-const type function `tyAt` over an interval is
    determined by its endpoints: a `usesT` on both sides cancels the input `t`, leaving plain
    monotonicity (no genuine cartesian corner needed). -/
theorem LFun.tyAt_corner (f h : LFun) {lo t hi : Ty}
    (hlo : SubTy lo t) (hhi : SubTy t hi)
    (Hlo : SubTy (f.tyAt lo) (h.tyAt lo)) (Hhi : SubTy (f.tyAt hi) (h.tyAt hi)) :
    SubTy (f.tyAt t) (h.tyAt t) := by
  obtain ⟨qf, pf, uf⟩ := f
  obtain ⟨qh, ph, uh⟩ := h
  cases uf <;> cases uh <;> simp only [LFun.tyAt] at Hlo Hhi ⊢
  · exact Hlo
  · exact SubTy.trans _ _ _ Hlo
      (SubTy.union_sub _ _ _ (SubTy.union_left _ _)
        (SubTy.trans _ _ _ hlo (SubTy.union_right _ _)))
  · exact SubTy.trans _ _ _
      (SubTy.union_sub _ _ _ (SubTy.union_left _ _)
        (SubTy.trans _ _ _ hhi (SubTy.union_right _ _))) Hhi
  · refine SubTy.union_sub _ _ _ ?_ (SubTy.union_right _ _)
    refine SubTy.trans _ _ _ (SubTy.union_left pf lo) ?_
    refine SubTy.trans _ _ _ Hlo ?_
    exact SubTy.union_sub _ _ _ (SubTy.union_left _ _)
      (SubTy.trans _ _ _ hlo (SubTy.union_right _ _))

/-- **`LFun` corner reduction.**  Within one requiredness branch, the per-label obligation
    over an input-type interval `[lo, hi]` follows from the two endpoints. -/
theorem LFun.corner_reduction (f h : LFun) {lo t hi : Ty}
    (hlo : SubTy lo t) (hhi : SubTy t hi)
    (Hlo : SubField (f.eval lo) (h.eval lo))
    (Hhi : SubField (f.eval hi) (h.eval hi)) :
    SubField (f.eval t) (h.eval t) := by
  have hty : SubTy (f.tyAt t) (h.tyAt t) :=
    LFun.tyAt_corner f h hlo hhi
      (by rw [← f.eval_ty lo, ← h.eval_ty lo]; exact subField_ty Hlo)
      (by rw [← f.eval_ty hi, ← h.eval_ty hi]; exact subField_ty Hhi)
  obtain ⟨qf, pf, uf⟩ := f
  obtain ⟨qh, ph, uh⟩ := h
  cases qf <;> cases qh <;> simp only [LFun.eval] at Hlo ⊢
  · exact SubField.opt_opt _ _ hty
  · cases Hlo
  · exact SubField.req_opt _ _ hty
  · exact SubField.req_req _ _ hty

/-- A **general combinator**: independent `req`- and `opt`-input branches.  Subsumes `FCmb`
    (its `aff` couples the branches) — in particular it can output a FIXED requiredness
    regardless of input requiredness, which the coupled peel produces. -/
structure GCmb where
  onReq : LFun   -- applied when the input field is `req t`
  onOpt : LFun   -- applied when the input field is `opt t`

/-- Apply a `GCmb` to an input field, dispatching on its requiredness. -/
def GCmb.app (g : GCmb) : FieldDesc → FieldDesc
  | .req t => g.onReq.eval t
  | .opt t => g.onOpt.eval t

/-- **`GCmb` corner reduction.**  Matches the shape of `FCmb.corner_reduction`: with the
    other rigids fixed, a rigid's field `d` confined to `[lo, hi]` satisfies the per-label
    obligation as soon as the two type-corners `(d.setTy lo.ty)` and `(d.setTy hi.ty)` do.
    Reduces per-requiredness-branch to `LFun.corner_reduction`. -/
theorem GCmb.corner_reduction {φ ψ : GCmb} {lo hi d : FieldDesc}
    (hlo : SubField lo d) (hhi : SubField d hi)
    (Hlo : SubField (φ.app (d.setTy lo.ty)) (ψ.app (d.setTy lo.ty)))
    (Hhi : SubField (φ.app (d.setTy hi.ty)) (ψ.app (d.setTy hi.ty))) :
    SubField (φ.app d) (ψ.app d) := by
  cases d with
  | req dt =>
    simp only [FieldDesc.setTy, GCmb.app] at Hlo Hhi ⊢
    exact LFun.corner_reduction φ.onReq ψ.onReq (subField_ty hlo) (subField_ty hhi) Hlo Hhi
  | opt dt =>
    simp only [FieldDesc.setTy, GCmb.app] at Hlo Hhi ⊢
    exact LFun.corner_reduction φ.onOpt ψ.onOpt (subField_ty hlo) (subField_ty hhi) Hlo Hhi

/-! ### `GCmb` subsumes `FCmb`

`FCmb` embeds into `GCmb`: its `const`/`aff` shapes are special cases where the two branches
are coupled.  This validates that `GCmb` is a genuine generalization (so everything the
`FCmb` peel handled is covered), and lets a rigid that occurs *only* in the rows (extracted to
an `FCmb` by `rowFieldAt_extract`) be lifted to a `GCmb` for the coupled peel. -/

/-- Whether a field descriptor is required. -/
def FieldDesc.isReq : FieldDesc → Bool
  | .req _ => true
  | .opt _ => false

/-- Embed an `FCmb` as a (branch-coupled) `GCmb`. -/
def FCmb.toGCmb : FCmb → GCmb
  | .const c => ⟨⟨c.isReq, c.ty, false⟩, ⟨c.isReq, c.ty, false⟩⟩
  | .aff A b => ⟨⟨true, b, true⟩, ⟨A.isReq, Ty.union A.ty b, true⟩⟩

/-- The embedding agrees with `FCmb.app` up to `FEquiv` (exact for `const`; `∪`-reordered for
    `aff`, since `FCmb.aff` outputs `t ∪ b` while the `GCmb` branch outputs `pre ∪ t`). -/
theorem FCmb.toGCmb_app : ∀ (φ : FCmb) (d : FieldDesc),
    FEquiv (φ.app d) ((φ.toGCmb).app d)
  | .const c, d => by cases c <;> cases d <;> exact FEquiv.refl _
  | .aff A b, .req t =>
    ⟨SubField.req_req _ _ (SubTy.union_comm t b), SubField.req_req _ _ (SubTy.union_comm b t)⟩
  | .aff A b, .opt t => by
    have e1 : SubTy (Ty.union A.ty (Ty.union t b)) (Ty.union (Ty.union A.ty b) t) :=
      SubTy.trans _ _ _ (subTy_union_mono (SubTy.refl _) (SubTy.union_comm t b))
        (subTy_union_assoc_ge A.ty b t)
    have e2 : SubTy (Ty.union (Ty.union A.ty b) t) (Ty.union A.ty (Ty.union t b)) :=
      SubTy.trans _ _ _ (subTy_union_assoc_le A.ty b t)
        (subTy_union_mono (SubTy.refl _) (SubTy.union_comm b t))
    cases A with
    | req w => exact ⟨SubField.req_req _ _ e1, SubField.req_req _ _ e2⟩
    | opt w => exact ⟨SubField.opt_opt _ _ e1, SubField.opt_opt _ _ e2⟩

/-! ### `GCmb` is closed under `mergeField` — the fold step

The fold over a spread's elements (each a `GCmb` of the peeled rigid's field `d`) is itself a
`GCmb`, because `mergeField` of two `GCmb`s is a `GCmb`.  Within a requiredness branch this is
`LFun.merge`: the `∪` of two branch-types is a branch-type (up to `∪`-associativity/commut-
ativity and — when both use `t` — idempotence). -/

/-- The `∪` of two branch-types (`pre₁∪t`/`pre₁` and `pre₂∪t`/`pre₂`) is `(pre₁∪pre₂)∪t` (or
    the constant `pre₁∪pre₂`), up to `SubTy` both ways.  `→` direction. -/
theorem LFun.tyAt_merge_le (g1 g2 : LFun) (t : Ty) :
    SubTy (LFun.tyAt ⟨true, Ty.union g1.pre g2.pre, g1.usesT || g2.usesT⟩ t)
          (Ty.union (g1.tyAt t) (g2.tyAt t)) := by
  obtain ⟨_, p1, u1⟩ := g1; obtain ⟨_, p2, u2⟩ := g2
  cases u1 <;> cases u2 <;>
    simp only [LFun.tyAt, Bool.or_self, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
  · exact SubTy.refl _
  · exact SubTy.union_sub _ _ _
      (SubTy.union_sub _ _ _ (SubTy.union_left _ _)
        (SubTy.trans _ _ _ (SubTy.union_left p2 t) (SubTy.union_right p1 _)))
      (SubTy.trans _ _ _ (SubTy.union_right p2 t) (SubTy.union_right p1 _))
  · exact SubTy.union_sub _ _ _
      (SubTy.union_sub _ _ _
        (SubTy.trans _ _ _ (SubTy.union_left p1 t) (SubTy.union_left _ p2))
        (SubTy.union_right _ _))
      (SubTy.trans _ _ _ (SubTy.union_right p1 t) (SubTy.union_left _ p2))
  · exact SubTy.union_sub _ _ _
      (SubTy.union_sub _ _ _
        (SubTy.trans _ _ _ (SubTy.union_left p1 t) (SubTy.union_left _ _))
        (SubTy.trans _ _ _ (SubTy.union_left p2 t) (SubTy.union_right _ _)))
      (SubTy.trans _ _ _ (SubTy.union_right p1 t) (SubTy.union_left _ _))

/-- `←` direction of `LFun.tyAt_merge_le`. -/
theorem LFun.tyAt_merge_ge (g1 g2 : LFun) (t : Ty) :
    SubTy (Ty.union (g1.tyAt t) (g2.tyAt t))
          (LFun.tyAt ⟨true, Ty.union g1.pre g2.pre, g1.usesT || g2.usesT⟩ t) := by
  obtain ⟨_, p1, u1⟩ := g1; obtain ⟨_, p2, u2⟩ := g2
  cases u1 <;> cases u2 <;>
    simp only [LFun.tyAt, Bool.or_self, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or]
  · exact SubTy.refl _
  · exact SubTy.union_sub _ _ _
      (SubTy.trans _ _ _ (SubTy.union_left p1 p2) (SubTy.union_left _ t))
      (SubTy.union_sub _ _ _
        (SubTy.trans _ _ _ (SubTy.union_right p1 p2) (SubTy.union_left _ t))
        (SubTy.union_right _ _))
  · exact SubTy.union_sub _ _ _
      (SubTy.union_sub _ _ _
        (SubTy.trans _ _ _ (SubTy.union_left p1 p2) (SubTy.union_left _ t))
        (SubTy.union_right _ _))
      (SubTy.trans _ _ _ (SubTy.union_right p1 p2) (SubTy.union_left _ t))
  · exact SubTy.union_sub _ _ _
      (SubTy.union_sub _ _ _
        (SubTy.trans _ _ _ (SubTy.union_left p1 p2) (SubTy.union_left _ t))
        (SubTy.union_right _ _))
      (SubTy.union_sub _ _ _
        (SubTy.trans _ _ _ (SubTy.union_right p1 p2) (SubTy.union_left _ t))
        (SubTy.union_right _ _))

/-- Merge two `LFun` branches (rightmost-wins, mirroring `mergeField`): a `req` right output
    overrides; otherwise the left requiredness is kept and the types union. -/
def LFun.merge (f1 f2 : LFun) : LFun :=
  match f2.q with
  | true => ⟨true, f2.pre, f2.usesT⟩
  | false => ⟨f1.q, Ty.union f1.pre f2.pre, f1.usesT || f2.usesT⟩

/-- `LFun.merge` computes `mergeField` of the two branch evaluations, up to `FEquiv`. -/
theorem LFun.merge_eval (f1 f2 : LFun) (t : Ty) :
    FEquiv ((f1.merge f2).eval t) (mergeField (f1.eval t) (f2.eval t)) := by
  obtain ⟨q1, p1, u1⟩ := f1
  obtain ⟨q2, p2, u2⟩ := f2
  cases q2
  · cases q1
    · exact ⟨SubField.opt_opt _ _ (LFun.tyAt_merge_le ⟨false, p1, u1⟩ ⟨false, p2, u2⟩ t),
             SubField.opt_opt _ _ (LFun.tyAt_merge_ge ⟨false, p1, u1⟩ ⟨false, p2, u2⟩ t)⟩
    · exact ⟨SubField.req_req _ _ (LFun.tyAt_merge_le ⟨true, p1, u1⟩ ⟨false, p2, u2⟩ t),
             SubField.req_req _ _ (LFun.tyAt_merge_ge ⟨true, p1, u1⟩ ⟨false, p2, u2⟩ t)⟩
  · exact FEquiv.refl _

/-- Merge two `GCmb`s per branch. -/
def GCmb.merge (g1 g2 : GCmb) : GCmb :=
  ⟨g1.onReq.merge g2.onReq, g1.onOpt.merge g2.onOpt⟩

/-- `GCmb.merge` computes `mergeField` of the two applications, up to `FEquiv`. -/
theorem GCmb.merge_app (g1 g2 : GCmb) (d : FieldDesc) :
    FEquiv ((g1.merge g2).app d) (mergeField (g1.app d) (g2.app d)) := by
  cases d with
  | req t => exact LFun.merge_eval g1.onReq g2.onReq t
  | opt t => exact LFun.merge_eval g1.onOpt g2.onOpt t

/-! ### General extraction — a coupled `rowFieldAt` is a `GCmb`

The KEY new capability for coupled soundness.  Given a *symbolic assignment* `sa : RowParam →
GCmb` (each rigid's field as a `GCmb` of the peeled rigid's field `d` — the peeled rigid maps
to the identity `GCmb`, a rigid pinned to a `d`-dependent value maps to a composite `GCmb`,
others to constants), `rowFieldAt (fun U => (sa U).app d) l r` is `(extractG sa l r).app d` up
to `FEquiv`.  Unlike `rowFieldAt_extract` (varies ONE rigid at its row positions, others
constant), this lets `d` flow through *several* rigids' assigned values at once. -/

/-- The constant `GCmb` (ignores its input). -/
def constGCmb (c : FieldDesc) : GCmb := ⟨⟨c.isReq, c.ty, false⟩, ⟨c.isReq, c.ty, false⟩⟩

@[simp] theorem constGCmb_app (c d : FieldDesc) : (constGCmb c).app d = c := by
  cases c <;> cases d <;> rfl

/-- The `GCmb` of one spread element under a symbolic assignment. -/
def elemGCmb (sa : RowParam → GCmb) (l : Label) : SpreadElem → GCmb
  | .simpleElem fs u => constGCmb (proj (normalize fs u) l)
  | .rowparam n => sa n

theorem elemGCmb_app (sa : RowParam → GCmb) (l : Label) (d : FieldDesc) :
    ∀ (e : SpreadElem),
      FEquiv (elemFieldAt (fun U => (sa U).app d) l e) ((elemGCmb sa l e).app d)
  | .simpleElem fs u => by simp only [elemFieldAt, elemGCmb, constGCmb_app]; exact FEquiv.refl _
  | .rowparam n => FEquiv.refl _

/-- Fold a spread's element `GCmb`s with `GCmb.merge`. -/
def foldGCmb (sa : RowParam → GCmb) (l : Label) : GCmb → List SpreadElem → GCmb
  | acc, [] => acc
  | acc, e :: es => foldGCmb sa l (acc.merge (elemGCmb sa l e)) es

theorem foldGCmb_app (sa : RowParam → GCmb) (l : Label) (d : FieldDesc) :
    ∀ (es : List SpreadElem) (init : GCmb),
      FEquiv (es.foldl (fun acc e => mergeField acc (elemFieldAt (fun U => (sa U).app d) l e))
                (init.app d))
             ((foldGCmb sa l init es).app d)
  | [], _ => FEquiv.refl _
  | e :: es, init => by
    rw [List.foldl_cons]
    refine FEquiv.trans (foldl_mergeField_fequiv_init es ?_)
      (foldGCmb_app sa l d es (init.merge (elemGCmb sa l e)))
    refine FEquiv.trans ?_ (GCmb.merge_app init (elemGCmb sa l e) d).symm
    exact FEquiv.mergeField (FEquiv.refl _) (elemGCmb_app sa l d e)

/-- The `GCmb` of a whole row under a symbolic assignment. -/
def extractG (sa : RowParam → GCmb) (l : Label) : Row → GCmb
  | .simple fs u => constGCmb (proj (normalize fs u) l)
  | .spread elems => foldGCmb sa l (constGCmb (.opt .bot)) elems

/-- **General extraction.**  `rowFieldAt` over a symbolic (per-rigid-`GCmb`) assignment is a
    single `GCmb` applied to the peeled field, up to `FEquiv`. -/
theorem rowFieldAt_extractG (sa : RowParam → GCmb) (l : Label) (d : FieldDesc) :
    ∀ (r : Row), FEquiv (rowFieldAt (fun U => (sa U).app d) l r) ((extractG sa l r).app d)
  | .simple fs u => by simp only [rowFieldAt, extractG, constGCmb_app]; exact FEquiv.refl _
  | .spread elems => by
    refine FEquiv.trans (spreadFieldAt_optBot (fun U => (sa U).app d) l elems) ?_
    have h := foldGCmb_app sa l d elems (constGCmb (.opt .bot))
    rw [constGCmb_app] at h
    exact h

/-- **Coupled single-rigid peel.**  The general analogue of `peel_step`: with the peeled
    rigid's field `d` flowing through a symbolic assignment `sa` (so `d` may occur both in the
    rows *and* inside other rigids' assigned values), the per-label obligation over `d`'s box
    `[lo, hi]` follows from the two type-corners.  `rowFieldAt_extractG` turns each side into a
    single `GCmb`; `GCmb.corner_reduction` (fixed-requiredness branches) finishes. -/
theorem peel_step_G (sa : RowParam → GCmb) (l : Label) (r s : Row)
    {lo hi d : FieldDesc} (hlo : SubField lo d) (hhi : SubField d hi)
    (Hlo : SubField (rowFieldAt (fun U => (sa U).app (d.setTy lo.ty)) l r)
                    (rowFieldAt (fun U => (sa U).app (d.setTy lo.ty)) l s))
    (Hhi : SubField (rowFieldAt (fun U => (sa U).app (d.setTy hi.ty)) l r)
                    (rowFieldAt (fun U => (sa U).app (d.setTy hi.ty)) l s)) :
    SubField (rowFieldAt (fun U => (sa U).app d) l r)
             (rowFieldAt (fun U => (sa U).app d) l s) := by
  have HloP := SubField.of_fequiv (rowFieldAt_extractG sa l (d.setTy lo.ty) r).symm
    (rowFieldAt_extractG sa l (d.setTy lo.ty) s).symm Hlo
  have HhiP := SubField.of_fequiv (rowFieldAt_extractG sa l (d.setTy hi.ty) r).symm
    (rowFieldAt_extractG sa l (d.setTy hi.ty) s).symm Hhi
  exact SubField.of_fequiv (rowFieldAt_extractG sa l d r) (rowFieldAt_extractG sa l d s)
    (GCmb.corner_reduction hlo hhi HloP HhiP)

/-! ### Building the symbolic assignment

The `GCmb`s that populate `sa` in the coupled peel: the **identity** (the peeled rigid maps to
its own field), `constGCmb` (an untouched rigid), and the **composite** `c.setTy((ψ.app d).ty)`
(a rigid pinned to a `d`-dependent box-endpoint, `ψ` = its bound-fold as an `FCmb`).  The
composite is where the FIXED requiredness — `GCmb`'s whole reason for being — appears. -/

/-- The identity `GCmb`: `idGCmb.app d ~ d`. -/
def idGCmb : GCmb := ⟨⟨true, .bot, true⟩, ⟨false, .bot, true⟩⟩

theorem idGCmb_app (d : FieldDesc) : FEquiv (idGCmb.app d) d := by
  cases d with
  | req t => exact ⟨SubField.req_req _ _ (SubTy.union_sub _ _ _ (SubTy.bot t) (SubTy.refl t)),
                    SubField.req_req _ _ (SubTy.union_right _ t)⟩
  | opt t => exact ⟨SubField.opt_opt _ _ (SubTy.union_sub _ _ _ (SubTy.bot t) (SubTy.refl t)),
                    SubField.opt_opt _ _ (SubTy.union_right _ t)⟩

/-- Force a `GCmb`'s output requiredness to `q` on both branches (keeping the type), modelling
    `setTy` of the application.  This is the FIXED-requiredness slot `FCmb` cannot express. -/
def GCmb.setTyReq (g : GCmb) (q : Bool) : GCmb :=
  ⟨⟨q, g.onReq.pre, g.onReq.usesT⟩, ⟨q, g.onOpt.pre, g.onOpt.usesT⟩⟩

theorem GCmb.setTyReq_app (g : GCmb) (c d : FieldDesc) :
    (g.setTyReq c.isReq).app d = c.setTy ((g.app d).ty) := by
  obtain ⟨⟨qr, pr, ur⟩, ⟨qo, po, uo⟩⟩ := g
  cases c <;> cases d <;> cases qr <;> cases qo <;> rfl

/-- `setTy` of `FEquiv`-equal applications is `FEquiv` (only the types matter). -/
theorem setTy_fequiv {a a' : FieldDesc} (h : FEquiv a a') (c : FieldDesc) :
    FEquiv (c.setTy a.ty) (c.setTy a'.ty) := by
  cases c with
  | req x => exact ⟨SubField.req_req _ _ (subField_ty h.1), SubField.req_req _ _ (subField_ty h.2)⟩
  | opt x => exact ⟨SubField.opt_opt _ _ (subField_ty h.1), SubField.opt_opt _ _ (subField_ty h.2)⟩

/-- The **composite `GCmb`** for a rigid pinned to a `d`-dependent box-endpoint: `c` is the
    pinned requiredness-bearer, `ψ` the bound-fold (as an `FCmb` of `d`). -/
def composeGCmb (c : FieldDesc) (ψ : FCmb) : GCmb := (ψ.toGCmb).setTyReq c.isReq

theorem composeGCmb_app (c : FieldDesc) (ψ : FCmb) (d : FieldDesc) :
    FEquiv ((composeGCmb c ψ).app d) (c.setTy ((ψ.app d).ty)) := by
  rw [composeGCmb, GCmb.setTyReq_app]
  exact setTy_fequiv (FCmb.toGCmb_app ψ d).symm c

end Splat
