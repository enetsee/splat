import Splat.Syntax

/-!
# Subtyping relations and the mergeField algebra

`SubTy`/`SubField`/`SubField_row` (mutual), reflexivity/transitivity, monotonicity of
`mergeField`/`mergeSimple`; the `∪`/`mergeField` algebra (assoc, `FEquiv`, cancellation)
and `evalRow_mono` used by the Stage-3 corner reduction.
-/

namespace Splat

/- ## 6. Subtyping relations                                           -/
/- ------------------------------------------------------------------ -/

/-
  SubTy, SubField and SubField_row are mutually recursive:
    SubTy.shape_sub  uses SubField_row
    SubField         uses SubTy
    SubField_row.mk  uses SubField (pointwise, via `proj`)
-/
mutual
  /-- Subtyping on types. -/
  inductive SubTy : Ty → Ty → Prop where
    | refl        : ∀ t,     SubTy t t
    | top         : ∀ t,     SubTy t .top
    | bot         : ∀ t,     SubTy .bot t
    | union_left  : ∀ t u,   SubTy t (.union t u)
    | union_right : ∀ t u,   SubTy u (.union t u)
    | union_comm  : ∀ t u,   SubTy (.union t u) (.union u t)
    | union_sub   : ∀ t u v, SubTy t v → SubTy u v → SubTy (.union t u) v
    | trans       : ∀ t u v, SubTy t u → SubTy u v → SubTy t v
    | shape_sub   : ∀ r p,   SubField_row r p →
                              SubTy (.shape (.simple r.fields r.unknown))
                                    (.shape (.simple p.fields p.unknown))

  /-- Subfield relation.  Note: `Opt ≤ Req` is intentionally absent. -/
  inductive SubField : FieldDesc → FieldDesc → Prop where
    | req_req : ∀ t u, SubTy t u → SubField (.req t) (.req u)
    | opt_opt : ∀ t u, SubTy t u → SubField (.opt t) (.opt u)
    | req_opt : ∀ t u, SubTy t u → SubField (.req t) (.opt u)

  /-- Pointwise subrow on simple rows: every label's projection is a subfield. -/
  inductive SubField_row : SimpleRow → SimpleRow → Prop where
    | mk : ∀ r p, (∀ l, SubField (proj r l) (proj p l)) → SubField_row r p
end

/-- Extract the pointwise condition from a `SubField_row`. -/
def SubField_row.at (h : SubField_row r p) (l : Label) : SubField (proj r l) (proj p l) :=
  match h with | .mk _ _ f => f l

/-- Reflexivity of `SubTy`. -/
theorem subTy_refl (t : Ty) : SubTy t t := .refl t

/-- Reflexivity of `SubField`. -/
theorem subField_refl (d : FieldDesc) : SubField d d :=
  match d with
  | .req t => .req_req t t (.refl t)
  | .opt t => .opt_opt t t (.refl t)

/-- Reflexivity of `SubField_row`. -/
theorem SubField_row.refl (r : SimpleRow) : SubField_row r r :=
  .mk r r fun l => subField_refl (proj r l)

/-- Transitivity of `SubField`. -/
theorem subField_trans {d d' d'' : FieldDesc}
    (h1 : SubField d d') (h2 : SubField d' d'') : SubField d d'' := by
  match h1, h2 with
  | .req_req _ _ ht1, .req_req _ _ ht2 => exact .req_req _ _ (.trans _ _ _ ht1 ht2)
  | .req_req _ _ ht1, .req_opt _ _ ht2 => exact .req_opt _ _ (.trans _ _ _ ht1 ht2)
  | .opt_opt _ _ ht1, .opt_opt _ _ ht2 => exact .opt_opt _ _ (.trans _ _ _ ht1 ht2)
  | .req_opt _ _ ht1, .opt_opt _ _ ht2 => exact .req_opt _ _ (.trans _ _ _ ht1 ht2)

/-- Transitivity of `SubField_row`. -/
theorem SubField_row.trans {r r' r'' : SimpleRow}
    (h1 : SubField_row r r') (h2 : SubField_row r' r'') : SubField_row r r'' :=
  .mk _ _ fun l => subField_trans (h1.at l) (h2.at l)

/- ------------------------------------------------------------------ -/
/- ## 7. Monotonicity of mergeField and mergeSimple                  -/
/- ------------------------------------------------------------------ -/

/-- `mergeField` is monotone in both arguments with respect to `SubField`. -/
theorem mergeField_mono {dl dl' dr dr' : FieldDesc}
    (hl : SubField dl dl') (hr : SubField dr dr') :
    SubField (mergeField dl dr) (mergeField dl' dr') := by
  have union_mono : ∀ a a' b b' : Ty, SubTy a a' → SubTy b b' → SubTy (.union a b) (.union a' b') :=
    fun a a' b b' ha hb => SubTy.union_sub _ _ _
      (SubTy.trans _ _ _ ha (SubTy.union_left _ _))
      (SubTy.trans _ _ _ hb (SubTy.union_right _ _))
  match dr, dr', hr with
  | .req t, .req t', SubField.req_req _ _ ht =>
    simp only [mergeField]; exact SubField.req_req _ _ ht
  | .opt t, .opt t', SubField.opt_opt _ _ ht =>
    simp only [mergeField]
    match dl, dl', hl with
    | .req u, .req u', SubField.req_req _ _ hu =>
      exact SubField.req_req _ _ (union_mono _ _ _ _ hu ht)
    | .req u, .opt u', SubField.req_opt _ _ hu =>
      exact SubField.req_opt _ _ (union_mono _ _ _ _ hu ht)
    | .opt u, .opt u', SubField.opt_opt _ _ hu =>
      exact SubField.opt_opt _ _ (union_mono _ _ _ _ hu ht)
  | .req t, .opt t', SubField.req_opt _ _ ht =>
    match dl, dl', hl with
    | .req u, .req u', SubField.req_req _ _ hu =>
      simp only [mergeField]
      exact SubField.req_req _ _ (SubTy.trans _ _ _ ht (SubTy.union_right _ _))
    | .req u, .opt u', SubField.req_opt _ _ hu =>
      simp only [mergeField]
      exact SubField.req_opt _ _ (SubTy.trans _ _ _ ht (SubTy.union_right _ _))
    | .opt u, .opt u', SubField.opt_opt _ _ hu =>
      simp only [mergeField]
      exact SubField.req_opt _ _ (SubTy.trans _ _ _ ht (SubTy.union_right _ _))

/-- `mergeSimple` is monotone in both arguments with respect to `SubField_row`. -/
theorem mergeSimple_mono {l l' r r' : SimpleRow}
    (hl : SubField_row l l') (hr : SubField_row r r') :
    SubField_row (mergeSimple l r) (mergeSimple l' r') := by
  apply SubField_row.mk
  intro x
  rw [proj_mergeSimple, proj_mergeSimple]
  exact mergeField_mono (hl.at x) (hr.at x)

/- ------------------------------------------------------------------ -/
/- ## 7a. Stage-3 engine: monotonicity of evaluation in the environment -/
/- ------------------------------------------------------------------ -/

/-- A `mergeField` left-fold is monotone in the running accumulator and pointwise in
    each merged field.  This is the per-label engine of the corner reduction:
    a spread row's projection at a label is exactly such a fold (`proj_foldl_mergeSimple`),
    so it is monotone in each rigid's field value. -/
theorem foldl_mergeField_mono {α : Type} (f g : α → FieldDesc)
    (hfg : ∀ a, SubField (f a) (g a)) :
    ∀ (xs : List α) {i i' : FieldDesc}, SubField i i' →
      SubField (xs.foldl (fun acc a => mergeField acc (f a)) i)
               (xs.foldl (fun acc a => mergeField acc (g a)) i')
  | [], _, _, hi => hi
  | a :: xs, _, _, hi => foldl_mergeField_mono f g hfg xs (mergeField_mono hi (hfg a))

/-- A single spread element is monotone in the environment (`simpleElem` is
    `ρ`-independent; a `rowparam` follows the environment). -/
theorem evalElem_mono {ρ ρ' : GEnv} (h : ∀ n, SubField_row (ρ n) (ρ' n)) :
    ∀ e, SubField_row (evalElem ρ e) (evalElem ρ' e)
  | .simpleElem _ _ => SubField_row.refl _
  | .rowparam n => h n

/-- The `mergeSimple` left-fold over evaluated spread elements is monotone in the
    environment (and the accumulator). -/
theorem foldl_mergeSimple_mono {ρ ρ' : GEnv} (h : ∀ n, SubField_row (ρ n) (ρ' n)) :
    ∀ (es : List SpreadElem) {i i' : SimpleRow}, SubField_row i i' →
      SubField_row (es.foldl (fun acc e => mergeSimple acc (evalElem ρ e)) i)
                   (es.foldl (fun acc e => mergeSimple acc (evalElem ρ' e)) i')
  | [], _, _, hi => hi
  | e :: es, _, _, hi =>
    foldl_mergeSimple_mono h es (mergeSimple_mono hi (evalElem_mono h e))

/-- **Evaluation is monotone in the environment.**  If `ρ ≤ ρ'` pointwise on every
    rigid (as `SubField_row`), then `⟦r⟧ρ ≤ ⟦r⟧ρ'`. -/
theorem evalRow_mono {ρ ρ' : GEnv} (h : ∀ n, SubField_row (ρ n) (ρ' n)) :
    ∀ r, SubField_row (evalRow ρ r) (evalRow ρ' r)
  | .simple _ _ => SubField_row.refl _
  | .spread [] => SubField_row.refl _
  | .spread (e :: es) =>
    show SubField_row (evalSpread ρ (e :: es)) (evalSpread ρ' (e :: es))
    from foldl_mergeSimple_mono h es (evalElem_mono h e)

/- ------------------------------------------------------------------ -/
/- ## 7b. Stage-3 engine: associativity of mergeField (up to SubField) -/
/- ------------------------------------------------------------------ -/

/-- `∪` is monotone in both arguments for `SubTy`. -/
theorem subTy_union_mono {a a' b b' : Ty} (ha : SubTy a a') (hb : SubTy b b') :
    SubTy (.union a b) (.union a' b') :=
  SubTy.union_sub _ _ _
    (SubTy.trans _ _ _ ha (SubTy.union_left _ _))
    (SubTy.trans _ _ _ hb (SubTy.union_right _ _))

/-- **Cancellation (req branch).**  A shared union summand `v` may be enlarged on both
    sides simultaneously: this is why the corner reduction holds for a rigid that occurs
    on *both* sides (its field's antitone-left effect is cancelled). -/
theorem subTy_union_cancel_l {Er Es v v' : Ty} (hv : SubTy v v')
    (h : SubTy (.union v Er) (.union v Es)) :
    SubTy (.union v' Er) (.union v' Es) :=
  SubTy.union_sub _ _ _
    (SubTy.union_left v' Es)
    (SubTy.trans _ _ _ (SubTy.union_right v Er)
      (SubTy.trans _ _ _ h (subTy_union_mono hv (SubTy.refl Es))))

/-- **Cancellation (opt branch).**  Same idea with the shared summand `lo` nested inside
    a fixed prefix (`wr`/`ws`) and suffix (`br`/`bs`) on each side. -/
theorem subTy_opt_cancel {wr ws br bs lo dt : Ty} (hd : SubTy lo dt)
    (h : SubTy (.union wr (.union lo br)) (.union ws (.union lo bs))) :
    SubTy (.union wr (.union dt br)) (.union ws (.union dt bs)) := by
  have hmono : SubTy (.union ws (.union lo bs)) (.union ws (.union dt bs)) :=
    subTy_union_mono (SubTy.refl ws) (subTy_union_mono hd (SubTy.refl bs))
  refine SubTy.union_sub _ _ _ ?_ ?_
  · exact SubTy.trans _ _ _ (SubTy.union_left wr (.union lo br))
      (SubTy.trans _ _ _ h hmono)
  · refine SubTy.union_sub _ _ _ ?_ ?_
    · exact SubTy.trans _ _ _ (SubTy.union_left dt bs) (SubTy.union_right ws (.union dt bs))
    · exact SubTy.trans _ _ _
        (SubTy.trans _ _ _ (SubTy.union_right lo br) (SubTy.union_right wr (.union lo br)))
        (SubTy.trans _ _ _ h hmono)

/-- Union associativity for `SubTy` (`∪` is a free constructor, so this holds only up
    to `SubTy`, not on the nose). -/
theorem subTy_union_assoc_le (a b c : Ty) :
    SubTy (.union (.union a b) c) (.union a (.union b c)) :=
  SubTy.union_sub _ _ _
    (SubTy.union_sub _ _ _
      (SubTy.union_left _ _)
      (SubTy.trans _ _ _ (SubTy.union_left b c) (SubTy.union_right a _)))
    (SubTy.trans _ _ _ (SubTy.union_right b c) (SubTy.union_right a _))

theorem subTy_union_assoc_ge (a b c : Ty) :
    SubTy (.union a (.union b c)) (.union (.union a b) c) :=
  SubTy.union_sub _ _ _
    (SubTy.trans _ _ _ (SubTy.union_left a b) (SubTy.union_left _ c))
    (SubTy.union_sub _ _ _
      (SubTy.trans _ _ _ (SubTy.union_right a b) (SubTy.union_left _ c))
      (SubTy.union_right _ _))

/-- `mergeField` is associative **up to `SubField`** (the difference is union
    reassociation, absorbed by `SubTy`).  This lets a rigid's slot in a `mergeField`
    fold be regrouped into the affine form `mergeField P (mergeField d S)`. -/
theorem mergeField_assoc_le (a b c : FieldDesc) :
    SubField (mergeField (mergeField a b) c) (mergeField a (mergeField b c)) := by
  cases c with
  | req t => exact subField_refl _
  | opt u =>
    cases b with
    | req v => exact subField_refl _
    | opt v =>
      cases a with
      | req w => exact SubField.req_req _ _ (subTy_union_assoc_le w v u)
      | opt w => exact SubField.opt_opt _ _ (subTy_union_assoc_le w v u)

theorem mergeField_assoc_ge (a b c : FieldDesc) :
    SubField (mergeField a (mergeField b c)) (mergeField (mergeField a b) c) := by
  cases c with
  | req t => exact subField_refl _
  | opt u =>
    cases b with
    | req v => exact subField_refl _
    | opt v =>
      cases a with
      | req w => exact SubField.req_req _ _ (subTy_union_assoc_ge w v u)
      | opt w => exact SubField.opt_opt _ _ (subTy_union_assoc_ge w v u)

/- ------------------------------------------------------------------ -/
/- ## 7c. Field equivalence (mutual `SubField`)                        -/
/- ------------------------------------------------------------------ -/

/-- Two fields are equivalent when each is a subfield of the other.  `mergeField`
    folds are associative/idempotent only up to this (because `∪` is a free
    constructor), so the affine-form extraction works modulo `FEquiv`. -/
def FEquiv (a b : FieldDesc) : Prop := SubField a b ∧ SubField b a

theorem FEquiv.refl (a : FieldDesc) : FEquiv a a := ⟨subField_refl a, subField_refl a⟩
theorem FEquiv.symm {a b : FieldDesc} (h : FEquiv a b) : FEquiv b a := ⟨h.2, h.1⟩
theorem FEquiv.trans {a b c : FieldDesc} (h1 : FEquiv a b) (h2 : FEquiv b c) : FEquiv a c :=
  ⟨subField_trans h1.1 h2.1, subField_trans h2.2 h1.2⟩

/-- `mergeField` is a congruence for `FEquiv`. -/
theorem FEquiv.mergeField {a a' b b' : FieldDesc} (ha : FEquiv a a') (hb : FEquiv b b') :
    FEquiv (mergeField a b) (mergeField a' b') :=
  ⟨mergeField_mono ha.1 hb.1, mergeField_mono ha.2 hb.2⟩

/-- Associativity of `mergeField` as a field equivalence. -/
theorem mergeField_assoc_equiv (a b c : FieldDesc) :
    FEquiv (mergeField (mergeField a b) c) (mergeField a (mergeField b c)) :=
  ⟨mergeField_assoc_le a b c, mergeField_assoc_ge a b c⟩

/-- Chaining `SubField` through `FEquiv` on either end. -/
theorem SubField.of_fequiv {a a' b b' : FieldDesc} (ha : FEquiv a a') (hb : FEquiv b b')
    (h : SubField a' b') : SubField a b :=
  subField_trans ha.1 (subField_trans h hb.2)

/- ------------------------------------------------------------------ -/


/-! ## Stage 2a — `SubField_row` reduces to a finite check

`SubField_row r s` is `∀ label`, but only the labels actually present in `r`/`s`
matter beyond the `unknown` bound: at any other (fresh) label both rows project to
`opt unknown`, so the absent-label obligation is the single field comparison
`SubField (opt r.unknown) (opt s.unknown)`.  Exposing the `unknown` obligation needs
a label outside the (finite) key sets — hence `Finset` + infinitude of `String`. -/

theorem subField_row_iff (r s : SimpleRow) :
    SubField_row r s
      ↔ (∀ l ∈ r.fields.map Prod.fst ++ s.fields.map Prod.fst,
            SubField (proj r l) (proj s l))
        ∧ SubField (.opt r.unknown) (.opt s.unknown) := by
  constructor
  · intro h
    refine ⟨fun l _ => h.at l, ?_⟩
    -- a label outside both key lists exposes the `unknown` obligation
    obtain ⟨l₀, hl₀⟩ :=
      Infinite.exists_notMem_finset
        (r.fields.map Prod.fst ++ s.fields.map Prod.fst).toFinset
    rw [List.mem_toFinset, List.mem_append, not_or] at hl₀
    have hr := proj_not_mem r l₀ hl₀.1
    have hs := proj_not_mem s l₀ hl₀.2
    have hl := h.at l₀
    rwa [hr, hs] at hl
  · rintro ⟨hfin, hunk⟩
    refine .mk r s (fun l => ?_)
    by_cases hl : l ∈ r.fields.map Prod.fst ++ s.fields.map Prod.fst
    · exact hfin l hl
    · rw [List.mem_append, not_or] at hl
      rw [proj_not_mem r l hl.1, proj_not_mem s l hl.2]
      exact hunk

end Splat
