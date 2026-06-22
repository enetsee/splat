import Splat.Subrow.Reduce

/-!
# The single-rigid corner reduction and affine extraction

`FCmb` + `corner_reduction`, the affine extraction of `rowFieldAt` in one rigid, and the
cartesian `peel_all`.
-/

namespace Splat

/-! ### Stage 3 — the single-rigid corner reduction

A rigid's contribution to a label's projection is, by associativity of `mergeField`,
one of two shapes as a function of its field `d`: **constant** (the rigid is absent /
overridden in that row) or **affine** `fun d => mergeField A (mergeField d (opt b))`.
For each, the projection is monotone in `d`; for the affine shape, on a `req`/`opt`
input it has a clean closed form.  The corner reduction follows: with the other rigids
fixed, the per-label obligation over `d`'s whole interval box follows from the four
corners (`req`/`opt` × type-lo/type-hi). -/

/-- A single rigid's contribution to a label's projection, as a function of its field. -/
inductive FCmb where
  | const : FieldDesc → FCmb
  | aff : FieldDesc → Ty → FCmb

def FCmb.app : FCmb → FieldDesc → FieldDesc
  | .const c, _ => c
  | .aff A b, d => mergeField A (mergeField d (.opt b))

@[simp] theorem FCmb.const_app (c d : FieldDesc) : (FCmb.const c).app d = c := rfl

@[simp] theorem FCmb.aff_app_req (A : FieldDesc) (b t : Ty) :
    (FCmb.aff A b).app (.req t) = .req (.union t b) := rfl

@[simp] theorem FCmb.aff_app_opt_req (w : Ty) (b t : Ty) :
    (FCmb.aff (.req w) b).app (.opt t) = .req (.union w (.union t b)) := rfl

@[simp] theorem FCmb.aff_app_opt_opt (w : Ty) (b t : Ty) :
    (FCmb.aff (.opt w) b).app (.opt t) = .opt (.union w (.union t b)) := rfl

/-- A combinator's projection is monotone in the rigid's field. -/
theorem FCmb.app_mono : ∀ (φ : FCmb) {d d' : FieldDesc}, SubField d d' →
    SubField (φ.app d) (φ.app d')
  | .const _, _, _, _ => subField_refl _
  | .aff A b, _, _, h =>
    mergeField_mono (subField_refl A) (mergeField_mono h (subField_refl (.opt b)))

/-- A subfield forces a subtype on the underlying types. -/
theorem subField_ty {d e : FieldDesc} (h : SubField d e) : SubTy d.ty e.ty := by
  cases h with
  | req_req _ _ h => exact h
  | opt_opt _ _ h => exact h
  | req_opt _ _ h => exact h

/-- Replace a field's type, keeping its requiredness (used to name the corner fields
    `(d.req, lo.ty)` and `(d.req, hi.ty)`). -/
def FieldDesc.setTy : FieldDesc → Ty → FieldDesc
  | .req _, t => .req t
  | .opt _, t => .opt t

/-- **Single-rigid corner reduction.**  With the other rigids fixed, a rigid's field `d`
    confined to `[lo, hi]` satisfies the per-label obligation as soon as the two corners
    `(d.req, lo.ty)` and `(d.req, hi.ty)` do.  Three of the four `(φ,ψ)` shape pairs are
    pure monotonicity; the affine/affine pair (rigid on both sides) uses the cancellation
    lemmas. -/
theorem FCmb.corner_reduction {φ ψ : FCmb} {lo hi d : FieldDesc}
    (hlo : SubField lo d) (hhi : SubField d hi)
    (Hlo : SubField (φ.app (d.setTy lo.ty)) (ψ.app (d.setTy lo.ty)))
    (Hhi : SubField (φ.app (d.setTy hi.ty)) (ψ.app (d.setTy hi.ty))) :
    SubField (φ.app d) (ψ.app d) := by
  have hlt : SubTy lo.ty d.ty := subField_ty hlo
  have hht : SubTy d.ty hi.ty := subField_ty hhi
  cases d with
  | req dt =>
    simp only [FieldDesc.setTy] at Hlo Hhi
    cases φ with
    | const cr => exact subField_trans Hlo (ψ.app_mono (SubField.req_req _ _ hlt))
    | aff Ar br =>
      cases ψ with
      | const cs =>
        exact subField_trans ((FCmb.aff Ar br).app_mono (SubField.req_req _ _ hht)) Hhi
      | aff As bs =>
        simp only [FCmb.aff_app_req] at Hlo ⊢
        exact SubField.req_req _ _ (subTy_union_cancel_l hlt (subField_ty Hlo))
  | opt dt =>
    simp only [FieldDesc.setTy] at Hlo Hhi
    cases φ with
    | const cr => exact subField_trans Hlo (ψ.app_mono (SubField.opt_opt _ _ hlt))
    | aff Ar br =>
      cases ψ with
      | const cs =>
        exact subField_trans ((FCmb.aff Ar br).app_mono (SubField.opt_opt _ _ hht)) Hhi
      | aff As bs =>
        cases Ar with
        | req wr =>
          cases As with
          | req ws =>
            simp only [FCmb.aff_app_opt_req] at Hlo ⊢
            exact SubField.req_req _ _ (subTy_opt_cancel hlt (subField_ty Hlo))
          | opt ws =>
            simp only [FCmb.aff_app_opt_req, FCmb.aff_app_opt_opt] at Hlo ⊢
            exact SubField.req_opt _ _ (subTy_opt_cancel hlt (subField_ty Hlo))
        | opt wr =>
          cases As with
          | req ws =>
            simp only [FCmb.aff_app_opt_opt, FCmb.aff_app_opt_req] at Hlo
            cases Hlo
          | opt ws =>
            simp only [FCmb.aff_app_opt_opt] at Hlo ⊢
            exact SubField.opt_opt _ _ (subTy_opt_cancel hlt (subField_ty Hlo))

/-! ### Stage 3 — affine extraction

`rowFieldAt (update g T d) l r`, as a function of the rigid `T`'s field `d`, is
`(some FCmb).app d` up to `FEquiv` (exact equality fails: `mergeField` folds reassociate
`∪`).  We build that combinator by folding two operations over the spread: `mergeFixed`
(merge a fixed element) and `mergeSelf` (merge `d` itself, at `T`'s occurrence).
Assumes each rigid occurs at most once per spread (so `mergeSelf` only ever hits a
`const`); `|T, T|` is degenerate and out of scope. -/

/-- Merge a fixed field on the right of a combinator. -/
def FCmb.mergeFixed : FCmb → FieldDesc → FCmb
  | .const a, c => .const (mergeField a c)
  | .aff _ _, .req t => .const (.req t)
  | .aff A b, .opt t => .aff A (.union b t)

/-- Merge the rigid's own field `d` on the right (used at `T`'s occurrence).  A *second*
    occurrence (`.aff` input) is still affine up to `FEquiv`: `b` is absorbed into `A`, since
    both only affect `opt` inputs (a `req` input overrides them). -/
def FCmb.mergeSelf : FCmb → FCmb
  | .const a => .aff a .bot
  | .aff A b => .aff (mergeField A (.opt b)) .bot

theorem mergeField_optBot_equiv (d : FieldDesc) : FEquiv (mergeField d (.opt .bot)) d := by
  cases d with
  | req t => exact ⟨SubField.req_req _ _ (SubTy.union_sub _ _ _ (SubTy.refl t) (SubTy.bot t)),
                    SubField.req_req _ _ (SubTy.union_left t .bot)⟩
  | opt t => exact ⟨SubField.opt_opt _ _ (SubTy.union_sub _ _ _ (SubTy.refl t) (SubTy.bot t)),
                    SubField.opt_opt _ _ (SubTy.union_left t .bot)⟩

theorem FCmb.mergeFixed_app : ∀ (φ : FCmb) (c d : FieldDesc),
    FEquiv ((φ.mergeFixed c).app d) (mergeField (φ.app d) c)
  | .const _, _, _ => FEquiv.refl _
  | .aff _ _, .req _, _ => FEquiv.refl _
  | .aff A b, .opt t, d => by
    show FEquiv (mergeField A (mergeField d (.opt (.union b t))))
                (mergeField (mergeField A (mergeField d (.opt b))) (.opt t))
    apply FEquiv.symm
    refine FEquiv.trans (mergeField_assoc_equiv A (mergeField d (.opt b)) (.opt t)) ?_
    exact FEquiv.mergeField (FEquiv.refl A) (mergeField_assoc_equiv d (.opt b) (.opt t))

theorem FCmb.mergeSelf_app_const (a d : FieldDesc) :
    FEquiv ((FCmb.const a).mergeSelf.app d) (mergeField a d) := by
  show FEquiv (mergeField a (mergeField d (.opt .bot))) (mergeField a d)
  exact FEquiv.mergeField (FEquiv.refl a) (mergeField_optBot_equiv d)

/-- The merge-`d`-twice helper: `(opt b) ⊕ d ~ ((d ⊕ opt b) ⊕ d)`.  On a `req` input both
    sides collapse to `d`; on an `opt` input both are `opt (b ∪ t)` modulo `∪`-idempotence. -/
theorem mergeField_self_optb (b : Ty) (d : FieldDesc) :
    FEquiv (mergeField (.opt b) d) (mergeField (mergeField d (.opt b)) d) := by
  cases d with
  | req t => exact FEquiv.refl _
  | opt t =>
    refine ⟨SubField.opt_opt _ _ ?_, SubField.opt_opt _ _ ?_⟩
    · exact SubTy.union_sub _ _ _
        (SubTy.trans _ _ _ (SubTy.union_right t b) (SubTy.union_left (Ty.union t b) t))
        (SubTy.union_right (Ty.union t b) t)
    · exact SubTy.union_sub _ _ _
        (SubTy.union_sub _ _ _ (SubTy.union_right b t) (SubTy.union_left b t))
        (SubTy.union_right b t)

/-- A *second* `mergeSelf` (on an `.aff`) still computes `mergeField (φ.app d) d` up to
    `FEquiv` — affine, via associativity and `mergeField_self_optb`. -/
theorem FCmb.mergeSelf_app_aff (A : FieldDesc) (b : Ty) (d : FieldDesc) :
    FEquiv ((FCmb.aff A b).mergeSelf.app d) (mergeField ((FCmb.aff A b).app d) d) := by
  show FEquiv (mergeField (mergeField A (.opt b)) (mergeField d (.opt .bot)))
              (mergeField (mergeField A (mergeField d (.opt b))) d)
  refine FEquiv.trans (FEquiv.mergeField (FEquiv.refl _) (mergeField_optBot_equiv d)) ?_
  refine FEquiv.trans (mergeField_assoc_equiv A (.opt b) d) ?_
  refine FEquiv.trans ?_ (FEquiv.symm (mergeField_assoc_equiv A (mergeField d (.opt b)) d))
  exact FEquiv.mergeField (FEquiv.refl A) (mergeField_self_optb b d)

/-- `mergeSelf φ` computes `mergeField (φ.app d) d` up to `FEquiv`, for *any* `φ` — so a rigid
    may occur any number of times in a spread (no `≤1`-occurrence restriction). -/
theorem FCmb.mergeSelf_app : ∀ (φ : FCmb) (d : FieldDesc),
    FEquiv (φ.mergeSelf.app d) (mergeField (φ.app d) d)
  | .const a, d => FCmb.mergeSelf_app_const a d
  | .aff A b, d => FCmb.mergeSelf_app_aff A b d

/-- Updating at `T` leaves a non-`T` element's field unchanged. -/
theorem elemFieldAt_update_ne {g0 : RowParam → FieldDesc} {T : RowParam} {d : FieldDesc}
    {l : Label} {e : SpreadElem} (h : e ≠ .rowparam T) :
    elemFieldAt (Function.update g0 T d) l e = elemFieldAt g0 l e := by
  cases e with
  | simpleElem fs u => rfl
  | rowparam n =>
    have hn : n ≠ T := fun hh => h (congrArg SpreadElem.rowparam hh)
    simp only [elemFieldAt]
    exact Function.update_of_ne hn d g0

/-- A `mergeField` left-fold respects `FEquiv` of the starting accumulator. -/
theorem foldl_mergeField_fequiv_init {F : SpreadElem → FieldDesc} :
    ∀ (es : List SpreadElem) {i i' : FieldDesc}, FEquiv i i' →
      FEquiv (es.foldl (fun acc e => mergeField acc (F e)) i)
             (es.foldl (fun acc e => mergeField acc (F e)) i')
  | [], _, _, h => h
  | e :: es, _, _, h =>
    foldl_mergeField_fequiv_init es (FEquiv.mergeField h (FEquiv.refl (F e)))

/-- **Extraction, no-`T` part:** folding a `T`-free element list is `mergeFixed`-folding
    the combinator (works for any starting `φ`). -/
theorem extract_nofT (g0 : RowParam → FieldDesc) (l : Label) (T : RowParam) (d : FieldDesc) :
    ∀ (es : List SpreadElem), (.rowparam T) ∉ es → ∀ (φ : FCmb),
      FEquiv (es.foldl (fun acc e => mergeField acc (elemFieldAt (Function.update g0 T d) l e))
                (φ.app d))
             ((es.foldl (fun ψ e => ψ.mergeFixed (elemFieldAt g0 l e)) φ).app d)
  | [], _, φ => FEquiv.refl _
  | e :: es, hT, φ => by
    have hne : e ≠ .rowparam T := fun he => hT (he ▸ List.mem_cons_self)
    have hT' : (.rowparam T) ∉ es := fun hm => hT (List.mem_cons_of_mem _ hm)
    simp only [List.foldl_cons, elemFieldAt_update_ne hne]
    exact FEquiv.trans
      (foldl_mergeField_fequiv_init es
        ((FCmb.mergeFixed_app φ (elemFieldAt g0 l e) d).symm))
      (extract_nofT g0 l T d es hT' (φ.mergeFixed (elemFieldAt g0 l e)))

/-- `opt ⊥` is a left identity for `mergeField` up to `FEquiv`. -/
theorem mergeField_optBot_left (x : FieldDesc) : FEquiv (mergeField (.opt .bot) x) x := by
  cases x with
  | req t => exact FEquiv.refl _
  | opt t => exact ⟨SubField.opt_opt _ _ (SubTy.union_sub _ _ _ (SubTy.bot t) (SubTy.refl t)),
                    SubField.opt_opt _ _ (SubTy.union_right .bot t)⟩

/-- A spread's projection equals the `mergeField`-fold from the neutral `opt ⊥` over all
    elements (no special first element).  Up to `FEquiv`. -/
theorem spreadFieldAt_optBot (h : RowParam → FieldDesc) (l : Label) :
    ∀ (elems : List SpreadElem),
      FEquiv (spreadFieldAt h l elems)
             (elems.foldl (fun acc e => mergeField acc (elemFieldAt h l e)) (.opt .bot))
  | [] => FEquiv.refl _
  | e :: es => by
    show FEquiv (es.foldl (fun acc e => mergeField acc (elemFieldAt h l e)) (elemFieldAt h l e))
                ((e :: es).foldl (fun acc e => mergeField acc (elemFieldAt h l e)) (.opt .bot))
    rw [List.foldl_cons]
    exact foldl_mergeField_fequiv_init es (mergeField_optBot_left (elemFieldAt h l e)).symm

/-- Does a spread element pick out the rigid `T`? -/
def occT (T : RowParam) : SpreadElem → Bool
  | .rowparam n => n == T
  | _ => false

theorem occT_iff (T : RowParam) (e : SpreadElem) : occT T e = true ↔ e = .rowparam T := by
  cases e with
  | simpleElem fs u => simp [occT]
  | rowparam n => simp [occT, beq_iff_eq]

/-- The combinator obtained by folding a spread, treating `T`'s occurrence as `mergeSelf`
    and every other element as a fixed `mergeFixed`. -/
def extractFold (T : RowParam) (g0 : RowParam → FieldDesc) (l : Label) : FCmb → List SpreadElem → FCmb
  | φ, [] => φ
  | φ, e :: es =>
      if occT T e then extractFold T g0 l φ.mergeSelf es
      else extractFold T g0 l (φ.mergeFixed (elemFieldAt g0 l e)) es

/-- **Extraction (full):** the spread's `mergeField`-fold (as a function of `T`'s field
    `d`) is `(extractFold …).app d`, up to `FEquiv`.  No occurrence restriction: each `T`
    occurrence is a `mergeSelf` (affine even on a second hit, via `mergeSelf_app`). -/
theorem extract_full (g0 : RowParam → FieldDesc) (l : Label) (T : RowParam) (d : FieldDesc) :
    ∀ (elems : List SpreadElem) (φ : FCmb),
      FEquiv (elems.foldl (fun acc e => mergeField acc (elemFieldAt (Function.update g0 T d) l e))
                (φ.app d))
             ((extractFold T g0 l φ elems).app d)
  | [], _ => FEquiv.refl _
  | e :: es, φ => by
    rw [List.foldl_cons]
    cases hb : occT T e with
    | true =>
      have heT : e = .rowparam T := (occT_iff T e).mp hb
      have helem : elemFieldAt (Function.update g0 T d) l e = d := by
        rw [heT]; exact Function.update_self T d g0
      rw [helem]
      simp only [extractFold, hb, if_true]
      exact FEquiv.trans
        (foldl_mergeField_fequiv_init es ((FCmb.mergeSelf_app φ d).symm))
        (extract_full g0 l T d es φ.mergeSelf)
    | false =>
      have hne : e ≠ .rowparam T := fun he => by
        rw [(occT_iff T e).mpr he] at hb; exact absurd hb (by simp)
      rw [elemFieldAt_update_ne hne]
      simp only [extractFold, hb, if_false]
      exact FEquiv.trans
        (foldl_mergeField_fequiv_init es ((FCmb.mergeFixed_app φ (elemFieldAt g0 l e) d).symm))
        (extract_full g0 l T d es (φ.mergeFixed (elemFieldAt g0 l e)))

/-- **Extraction (rows):** `rowFieldAt (update g0 T d) l r` is `(some FCmb).app d` up to
    `FEquiv` — `const` for a simple row, the `extractFold` for a spread (any occurrence
    count). -/
theorem rowFieldAt_extract (g0 : RowParam → FieldDesc) (l : Label) (T : RowParam) :
    ∀ (r : Row), ∃ φ : FCmb, ∀ d, FEquiv (rowFieldAt (Function.update g0 T d) l r) (φ.app d)
  | .simple fs u => ⟨.const (proj (normalize fs u) l), fun _ => FEquiv.refl _⟩
  | .spread elems =>
    ⟨extractFold T g0 l (.const (.opt .bot)) elems, fun d =>
      FEquiv.trans (spreadFieldAt_optBot (Function.update g0 T d) l elems)
        (extract_full g0 l T d elems (.const (.opt .bot)))⟩

/-- **Peel one rigid.**  At label `l`, the obligation under assignment `g` follows from
    the obligation at `g` with `T`'s field type-set to the interval endpoints `lo.ty`/`hi.ty`
    (the corner reduction, transported through the extraction). -/
theorem peel_step (g : RowParam → FieldDesc) (l : Label) (T : RowParam) (r s : Row)
    {lo hi : FieldDesc} (hlo : SubField lo (g T)) (hhi : SubField (g T) hi)
    (Hlo : SubField (rowFieldAt (Function.update g T ((g T).setTy lo.ty)) l r)
                    (rowFieldAt (Function.update g T ((g T).setTy lo.ty)) l s))
    (Hhi : SubField (rowFieldAt (Function.update g T ((g T).setTy hi.ty)) l r)
                    (rowFieldAt (Function.update g T ((g T).setTy hi.ty)) l s)) :
    SubField (rowFieldAt g l r) (rowFieldAt g l s) := by
  obtain ⟨φr, hφr⟩ := rowFieldAt_extract g l T r
  obtain ⟨φs, hφs⟩ := rowFieldAt_extract g l T s
  have hg : Function.update g T (g T) = g := Function.update_eq_self T g
  have HloP : SubField (φr.app ((g T).setTy lo.ty)) (φs.app ((g T).setTy lo.ty)) :=
    SubField.of_fequiv (hφr _).symm (hφs _).symm Hlo
  have HhiP : SubField (φr.app ((g T).setTy hi.ty)) (φs.app ((g T).setTy hi.ty)) :=
    SubField.of_fequiv (hφr _).symm (hφs _).symm Hhi
  have hcore : SubField (φr.app (g T)) (φs.app (g T)) :=
    FCmb.corner_reduction hlo hhi HloP HhiP
  have er := hφr (g T); rw [hg] at er
  have es := hφs (g T); rw [hg] at es
  exact SubField.of_fequiv er es hcore

/-- **Cartesian peel.**  At label `l`, the obligation under `g` follows once it holds at
    every corner-completion of `g` over the (nodup) rigid list `Ts` — peel one rigid at a
    time with `peel_step`, each branching into the `lo.ty`/`hi.ty` corners. -/
theorem peel_all (l : Label) (r s : Row)
    (box : RowParam → FieldDesc × FieldDesc) :
    ∀ (Ts : List RowParam), Ts.Nodup → ∀ (g : RowParam → FieldDesc),
      (∀ T ∈ Ts, SubField (box T).1 (g T) ∧ SubField (g T) (box T).2) →
      (∀ g' : RowParam → FieldDesc, (∀ U, U ∉ Ts → g' U = g U) →
        (∀ U ∈ Ts, g' U = (g U).setTy (box U).1.ty ∨ g' U = (g U).setTy (box U).2.ty) →
        SubField (rowFieldAt g' l r) (rowFieldAt g' l s)) →
      SubField (rowFieldAt g l r) (rowFieldAt g l s)
  | [], _, g, _, hchk => hchk g (fun _ _ => rfl) (fun U hU => by simp at hU)
  | T :: Ts', hnodup, g, hbox, hchk => by
    obtain ⟨hlo, hhi⟩ := hbox T List.mem_cons_self
    have hTnotin : T ∉ Ts' := (List.nodup_cons.mp hnodup).1
    have hnodup' : Ts'.Nodup := (List.nodup_cons.mp hnodup).2
    refine peel_step g l T r s hlo hhi ?_ ?_
    · refine peel_all l r s box Ts' hnodup'
        (Function.update g T ((g T).setTy (box T).1.ty)) ?_ ?_
      · intro U hU
        have hUneT : U ≠ T := fun h => hTnotin (h ▸ hU)
        rw [Function.update_of_ne hUneT]; exact hbox U (List.mem_cons_of_mem _ hU)
      · intro g' hag hcor
        refine hchk g' ?_ ?_
        · intro U hU
          rw [List.mem_cons, not_or] at hU
          rw [hag U hU.2, Function.update_of_ne hU.1]
        · intro U hU
          rw [List.mem_cons] at hU
          rcases hU with rfl | hU
          · rw [hag U hTnotin, Function.update_self]; exact Or.inl rfl
          · have hUneT : U ≠ T := fun h => hTnotin (h ▸ hU)
            have hc := hcor U hU; rw [Function.update_of_ne hUneT] at hc; exact hc
    · refine peel_all l r s box Ts' hnodup'
        (Function.update g T ((g T).setTy (box T).2.ty)) ?_ ?_
      · intro U hU
        have hUneT : U ≠ T := fun h => hTnotin (h ▸ hU)
        rw [Function.update_of_ne hUneT]; exact hbox U (List.mem_cons_of_mem _ hU)
      · intro g' hag hcor
        refine hchk g' ?_ ?_
        · intro U hU
          rw [List.mem_cons, not_or] at hU
          rw [hag U hU.2, Function.update_of_ne hU.1]
        · intro U hU
          rw [List.mem_cons] at hU
          rcases hU with rfl | hU
          · rw [hag U hTnotin, Function.update_self]; exact Or.inr rfl
          · have hUneT : U ≠ T := fun h => hTnotin (h ▸ hU)
            have hc := hcor U hU; rw [Function.update_of_ne hUneT] at hc; exact hc

/-- Setting a field's type yields a `req`/`opt` of that type (the requiredness survives). -/
theorem setTy_cases (d : FieldDesc) (t : Ty) : d.setTy t = .req t ∨ d.setTy t = .opt t := by
  cases d <;> simp [FieldDesc.setTy]


end Splat
