import Splat.Subtype.Checker

/-!
# Decidability of `SubTy`

The algorithmic relation `SubA`, its closure lemmas and transitivity-admissibility
(`SubA_trans`), completeness (`SubTy_complete`), fuel saturation, and
`Decidable (SubTy)`.
-/

namespace Splat

/-! ### Toward completeness: the algorithmic relation `SubA` and its closure lemmas -/

/-- Iterated fuel monotonicity. -/
theorem decSubTy_mono_le {m n t u} (hmn : m ≤ n) (h : decSubTy m t u = true) :
    decSubTy n t u = true := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact decSubTy_mono _ _ _ ih

/-- `t ≤ u` is *algorithmically* derivable: `decSubTy` succeeds at some fuel. -/
def SubA (t u : Ty) : Prop := ∃ n, decSubTy n t u = true

theorem SubA_sound {t u} (h : SubA t u) : SubTy t u :=
  h.elim (fun n hn => decSubTy_sound n t u hn)

theorem SubA_bot (v : Ty) : SubA .bot v := ⟨1, decSubTy_of_body rfl⟩

/-- Reflexivity, now recognised at *every* position by the leading equality check
    — including spread-shapes and duplicate-label shapes. -/
theorem SubA_refl (t : Ty) : SubA t t := ⟨1, decSubTy_refl 0 t⟩

/-- Everything is algorithmically below `top` (even `shape`-of-spread, via the `top`
    arm — that's why this holds for *all* `t`). -/
theorem SubA_top : ∀ t, SubA t .top
  | .top => ⟨1, decSubTy_of_body rfl⟩
  | .bot => ⟨1, decSubTy_of_body rfl⟩
  | .nat => ⟨1, decSubTy_of_body rfl⟩
  | .bool => ⟨1, decSubTy_of_body rfl⟩
  | .shape _ => ⟨1, decSubTy_of_body rfl⟩
  | .union a b =>
    match SubA_top a, SubA_top b with
    | ⟨na, ha⟩, ⟨nb, hb⟩ =>
      ⟨max na nb + 1, decSubTy_of_body (by
        simp only [decSubTyBody, Bool.and_eq_true]
        exact ⟨decSubTy_mono_le (le_max_left na nb) ha, decSubTy_mono_le (le_max_right na nb) hb⟩)⟩

/-- Union on the left (`union_sub`). -/
theorem SubA_unionL {a b u} (ha : SubA a u) (hb : SubA b u) : SubA (.union a b) u := by
  obtain ⟨na, ha⟩ := ha; obtain ⟨nb, hb⟩ := hb
  exact ⟨max na nb + 1, decSubTy_of_body (by
    simp only [decSubTyBody, Bool.and_eq_true]
    exact ⟨decSubTy_mono_le (le_max_left na nb) ha, decSubTy_mono_le (le_max_right na nb) hb⟩)⟩

mutual

/-- Union on the right, left injection (`union_left`).  Structural on `t`: for
    `t = union`, the checker matches `t` first, so it routes through `SubA_unionL`.
    The eq case (`union c d = a`) is handled by smaller-`t` recursions + `SubA_refl`. -/
theorem SubA_unionR1 : ∀ (t a b : Ty), SubA t a → SubA t (.union a b)
  | .bot, _, _, _ => ⟨1, decSubTy_of_body rfl⟩
  | .top, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inl hm)⟩
  | .nat, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inl hm)⟩
  | .bool, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inl hm)⟩
  | .shape _, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inl hm)⟩
  | .union c d, a, b, ⟨m, hm⟩ => by
    cases m with
    | zero => simp [decSubTy] at hm
    | succ m' =>
      rcases decSubTy_succ_inv hm with he | hm
      · subst he
        exact SubA_unionL
          (SubA_unionR1 c (.union c d) b (SubA_unionR1 c c d (SubA_refl c)))
          (SubA_unionR1 d (.union c d) b (SubA_unionR2 d c d (SubA_refl d)))
      · simp only [decSubTyBody, Bool.and_eq_true] at hm
        exact SubA_unionL (SubA_unionR1 c a b ⟨m', hm.1⟩) (SubA_unionR1 d a b ⟨m', hm.2⟩)

/-- Union on the right, right injection (`union_right`). -/
theorem SubA_unionR2 : ∀ (t a b : Ty), SubA t b → SubA t (.union a b)
  | .bot, _, _, _ => ⟨1, decSubTy_of_body rfl⟩
  | .top, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inr hm)⟩
  | .nat, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inr hm)⟩
  | .bool, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inr hm)⟩
  | .shape _, _, _, ⟨m, hm⟩ => ⟨m + 1, decSubTy_of_body (by simp only [decSubTyBody, Bool.or_eq_true]; exact Or.inr hm)⟩
  | .union c d, a, b, ⟨m, hm⟩ => by
    cases m with
    | zero => simp [decSubTy] at hm
    | succ m' =>
      rcases decSubTy_succ_inv hm with he | hm
      · subst he
        exact SubA_unionL
          (SubA_unionR2 c a (.union c d) (SubA_unionR1 c c d (SubA_refl c)))
          (SubA_unionR2 d a (.union c d) (SubA_unionR2 d c d (SubA_refl d)))
      · simp only [decSubTyBody, Bool.and_eq_true] at hm
        exact SubA_unionL (SubA_unionR2 c a b ⟨m', hm.1⟩) (SubA_unionR2 d a b ⟨m', hm.2⟩)

end

/-- A successful `decRowFields` check gives the field comparison at *every* label
    (labels outside the key sets reduce to the `unknown`-bound check). -/
theorem decRowFields_at {sub : Ty → Ty → Bool}
    {fs : List (Label × FieldDesc)} {fu : Ty} {gs : List (Label × FieldDesc)} {gu : Ty}
    (h : decRowFields sub fs fu gs gu = true) (l : Label) :
    decField sub (projRaw fs fu l) (projRaw gs gu l) = true := by
  simp only [decRowFields, Bool.and_eq_true, List.all_eq_true] at h
  by_cases hl : l ∈ fs.map Prod.fst ++ gs.map Prod.fst
  · exact h.1 l hl
  · rw [List.mem_append, not_or] at hl
    simp only [projRaw, lookup_eq_none_keys fs l hl.1, lookup_eq_none_keys gs l hl.2,
      Option.getD_none]
    exact h.2

/-- A looked-up field's type is strictly smaller than the enclosing `shape`
    (so `SubA_trans`'s `shape` case may recurse on field types). -/
theorem lookup_sizeOf : ∀ (fs : List (Label × FieldDesc)) (l : Label) (d : FieldDesc),
    fs.lookup l = some d → sizeOf d < sizeOf fs := by
  intro fs l d h
  induction fs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    simp only [List.lookup_cons] at h
    cases hb : (l == k) with
    | true =>
      simp only [hb] at h; simp only [Option.some.injEq] at h; subst h
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega
    | false =>
      simp only [hb] at h; have := ih h
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega

theorem projRaw_ty_sizeOf_lt (fs : List (Label × FieldDesc)) (fu : Ty) (l : Label) :
    sizeOf (projRaw fs fu l).ty < sizeOf (Ty.shape (Row.simple fs fu)) := by
  unfold projRaw
  cases h : fs.lookup l with
  | none =>
    simp only [Option.getD_none, FieldDesc.ty, Ty.shape.sizeOf_spec, Row.simple.sizeOf_spec]; omega
  | some d =>
    have hd := lookup_sizeOf fs l d h
    simp only [Option.getD_some, Ty.shape.sizeOf_spec, Row.simple.sizeOf_spec]
    cases d with
    | req t => simp only [FieldDesc.ty, FieldDesc.req.sizeOf_spec] at *; omega
    | opt t => simp only [FieldDesc.ty, FieldDesc.opt.sizeOf_spec] at *; omega

/-- Inverting `union` on the left of `SubA`. -/
theorem SubA_union_left_inv {a b w} (h : SubA (.union a b) w) : SubA a w ∧ SubA b w := by
  obtain ⟨m, hm⟩ := h
  cases m with
  | zero => simp [decSubTy] at hm
  | succ m' =>
    rcases decSubTy_succ_inv hm with he | hm
    · subst he
      exact ⟨SubA_unionR1 a a b (SubA_refl a), SubA_unionR2 b a b (SubA_refl b)⟩
    · simp only [decSubTyBody, Bool.and_eq_true] at hm
      exact ⟨⟨m', hm.1⟩, ⟨m', hm.2⟩⟩

/-- A uniform fuel works for finitely many per-label field checks (max of the
    individual fuels, via `decField_mono` + `decSubTy_mono_le`). -/
theorem exists_uniform (f g : Label → FieldDesc) (keys : List Label)
    (H : ∀ l ∈ keys, ∃ k, decField (decSubTy k) (f l) (g l) = true) :
    ∃ K, ∀ l ∈ keys, decField (decSubTy K) (f l) (g l) = true := by
  induction keys with
  | nil => exact ⟨0, by simp⟩
  | cons l ls ih =>
    obtain ⟨kl, hkl⟩ := H l List.mem_cons_self
    obtain ⟨K, hK⟩ := ih (fun l' hl' => H l' (List.mem_cons_of_mem _ hl'))
    refine ⟨max kl K, fun l' hl' => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact decField_mono (fun _ _ h => decSubTy_mono_le (le_max_left kl K) h) _ _ hkl
    · exact decField_mono (fun _ _ h => decSubTy_mono_le (le_max_right kl K) h) _ _ (hK l' hl')

/-- Field-level transitivity, given type-level transitivity (`Ht`, supplied by
    `SubA_trans`'s IH).  Requiredness composes: `opt ≤ req` never occurs. -/
theorem decField_trans {d e f : FieldDesc}
    (Ht : SubA d.ty e.ty → SubA e.ty f.ty → SubA d.ty f.ty)
    (h1 : ∃ m, decField (decSubTy m) d e = true)
    (h2 : ∃ n, decField (decSubTy n) e f = true) :
    ∃ k, decField (decSubTy k) d f = true := by
  obtain ⟨m, h1⟩ := h1; obtain ⟨n, h2⟩ := h2
  cases d with
  | req dt =>
    cases e with
    | req et =>
      cases f with
      | req ft =>
        simp only [decField, FieldDesc.ty] at h1 h2 ⊢
        obtain ⟨k, hk⟩ := Ht ⟨m, h1⟩ ⟨n, h2⟩; exact ⟨k, hk⟩
      | opt ft =>
        simp only [decField, FieldDesc.ty] at h1 h2 ⊢
        obtain ⟨k, hk⟩ := Ht ⟨m, h1⟩ ⟨n, h2⟩; exact ⟨k, hk⟩
    | opt et =>
      cases f with
      | req ft => simp [decField] at h2
      | opt ft =>
        simp only [decField, FieldDesc.ty] at h1 h2 ⊢
        obtain ⟨k, hk⟩ := Ht ⟨m, h1⟩ ⟨n, h2⟩; exact ⟨k, hk⟩
  | opt dt =>
    cases e with
    | req et => simp [decField] at h1
    | opt et =>
      cases f with
      | req ft => simp [decField] at h2
      | opt ft =>
        simp only [decField, FieldDesc.ty] at h1 h2 ⊢
        obtain ⟨k, hk⟩ := Ht ⟨m, h1⟩ ⟨n, h2⟩; exact ⟨k, hk⟩

/-- Row-fields transitivity, given per-label and unknown-bound type-level
    transitivity (supplied by `SubA_trans`'s IH on the strictly-smaller field
    types).  Combines per-label `decField_trans` under a uniform fuel. -/
theorem decRowFields_trans {fs fu gs gu ks ku}
    (Htr : ∀ l, SubA (projRaw fs fu l).ty (projRaw gs gu l).ty →
                SubA (projRaw gs gu l).ty (projRaw ks ku l).ty →
                SubA (projRaw fs fu l).ty (projRaw ks ku l).ty)
    (Htu : SubA fu gu → SubA gu ku → SubA fu ku)
    (h1 : ∃ m, decRowFields (decSubTy m) fs fu gs gu = true)
    (h2 : ∃ n, decRowFields (decSubTy n) gs gu ks ku = true) :
    ∃ K, decRowFields (decSubTy K) fs fu ks ku = true := by
  obtain ⟨m, h1⟩ := h1; obtain ⟨n, h2⟩ := h2
  have hf : ∀ l, ∃ k, decField (decSubTy k) (projRaw fs fu l) (projRaw ks ku l) = true :=
    fun l => decField_trans (Htr l) ⟨m, decRowFields_at h1 l⟩ ⟨n, decRowFields_at h2 l⟩
  obtain ⟨K1, hK1⟩ := exists_uniform (projRaw fs fu) (projRaw ks ku)
    (fs.map Prod.fst ++ ks.map Prod.fst) (fun l _ => hf l)
  have hu1 : decField (decSubTy m) (.opt fu) (.opt gu) = true := by
    simp only [decRowFields, Bool.and_eq_true] at h1; exact h1.2
  have hu2 : decField (decSubTy n) (.opt gu) (.opt ku) = true := by
    simp only [decRowFields, Bool.and_eq_true] at h2; exact h2.2
  obtain ⟨K2, hK2⟩ :=
    decField_trans (d := .opt fu) (e := .opt gu) (f := .opt ku) Htu ⟨m, hu1⟩ ⟨n, hu2⟩
  refine ⟨max K1 K2, ?_⟩
  simp only [decRowFields, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro l hl
    exact decField_mono (fun _ _ h => decSubTy_mono_le (le_max_left K1 K2) h) _ _ (hK1 l hl)
  · exact decField_mono (fun _ _ h => decSubTy_mono_le (le_max_right K1 K2) h) _ _ hK2

/-- Row-fields completeness: per-label field successes (incl. the `unknown` bound at
    a fresh label) assemble into a `decRowFields` success at a uniform fuel. -/
theorem decRowFields_complete {fs fu gs gu}
    (H : ∀ l, ∃ k, decField (decSubTy k) (projRaw fs fu l) (projRaw gs gu l) = true) :
    ∃ K, decRowFields (decSubTy K) fs fu gs gu = true := by
  obtain ⟨K1, hK1⟩ := exists_uniform (projRaw fs fu) (projRaw gs gu)
    (fs.map Prod.fst ++ gs.map Prod.fst) (fun l _ => H l)
  obtain ⟨l₀, hl₀⟩ :=
    Infinite.exists_notMem_finset (fs.map Prod.fst ++ gs.map Prod.fst).toFinset
  rw [List.mem_toFinset, List.mem_append, not_or] at hl₀
  obtain ⟨K2, hK2⟩ := H l₀
  simp only [projRaw, lookup_eq_none_keys fs l₀ hl₀.1, lookup_eq_none_keys gs l₀ hl₀.2,
    Option.getD_none] at hK2
  refine ⟨max K1 K2, ?_⟩
  simp only [decRowFields, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]; intro l hl
    exact decField_mono (fun _ _ h => decSubTy_mono_le (le_max_left K1 K2) h) _ _ (hK1 l hl)
  · exact decField_mono (fun _ _ h => decSubTy_mono_le (le_max_right K1 K2) h) _ _ hK2

/-- Transitivity-admissibility of the syntax-directed checker (cut-elimination
    style).  Strong induction on `sizeOf t + sizeOf w + sizeOf v`; every
    recursive `step` strictly shrinks that measure — the `shape/shape/shape`
    case recurses only on the strictly-smaller field types (`projRaw_ty_sizeOf_lt`)
    via `decRowFields_trans`. -/
theorem SubA_trans : ∀ (t w v : Ty), SubA t w → SubA w v → SubA t v := by
  suffices H : ∀ N t w v, sizeOf t + sizeOf w + sizeOf v ≤ N →
      SubA t w → SubA w v → SubA t v from fun t w v => H _ t w v le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro t w v hN htw hwv
    -- recurse only at strictly smaller measure
    have step : ∀ (a b c : Ty), sizeOf a + sizeOf b + sizeOf c < N →
        SubA a b → SubA b c → SubA a c :=
      fun a b c hlt => IH (sizeOf a + sizeOf b + sizeOf c) hlt a b c le_rfl
    obtain ⟨m, hm⟩ := htw
    cases m with
    | zero => simp [decSubTy] at hm
    | succ m =>
      rcases decSubTy_succ_inv hm with rfl | hm
      · exact hwv
      cases t with
      | bot => exact SubA_bot v
      | union a b =>
        simp only [decSubTyBody, Bool.and_eq_true] at hm
        exact SubA_unionL
          (step a w v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm.1⟩ hwv)
          (step b w v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm.2⟩ hwv)
      | top =>
        cases w with
        | top => exact hwv
        | union c d =>
          simp only [decSubTyBody, Bool.or_eq_true] at hm
          obtain ⟨hc, hd⟩ := SubA_union_left_inv hwv
          rcases hm with hm | hm
          · exact step .top c v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hc
          · exact step .top d v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hd
        | bot => simp [decSubTyBody] at hm
        | nat => simp [decSubTyBody] at hm
        | bool => simp [decSubTyBody] at hm
        | shape r => simp [decSubTyBody] at hm
      | nat =>
        cases w with
        | nat => exact hwv
        | top =>
          obtain ⟨n, hn⟩ := hwv
          cases n with
          | zero => simp [decSubTy] at hn
          | succ n =>
            rcases decSubTy_succ_inv hn with rfl | hn
            · exact SubA_top .nat
            cases v with
            | top => exact SubA_top .nat
            | union e f =>
              simp only [decSubTyBody, Bool.or_eq_true] at hn
              rcases hn with hn | hn
              · exact SubA_unionR1 .nat e f
                  (step .nat .top e (by simp only [Ty.union.sizeOf_spec] at hN; omega)
                    (SubA_top .nat) ⟨n, hn⟩)
              · exact SubA_unionR2 .nat e f
                  (step .nat .top f (by simp only [Ty.union.sizeOf_spec] at hN; omega)
                    (SubA_top .nat) ⟨n, hn⟩)
            | bot => simp [decSubTyBody] at hn
            | nat => simp [decSubTyBody] at hn
            | bool => simp [decSubTyBody] at hn
            | shape r => simp [decSubTyBody] at hn
        | union c d =>
          simp only [decSubTyBody, Bool.or_eq_true] at hm
          obtain ⟨hc, hd⟩ := SubA_union_left_inv hwv
          rcases hm with hm | hm
          · exact step .nat c v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hc
          · exact step .nat d v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hd
        | bot => simp [decSubTyBody] at hm
        | bool => simp [decSubTyBody] at hm
        | shape r => simp [decSubTyBody] at hm
      | bool =>
        cases w with
        | bool => exact hwv
        | top =>
          obtain ⟨n, hn⟩ := hwv
          cases n with
          | zero => simp [decSubTy] at hn
          | succ n =>
            rcases decSubTy_succ_inv hn with rfl | hn
            · exact SubA_top .bool
            cases v with
            | top => exact SubA_top .bool
            | union e f =>
              simp only [decSubTyBody, Bool.or_eq_true] at hn
              rcases hn with hn | hn
              · exact SubA_unionR1 .bool e f
                  (step .bool .top e (by simp only [Ty.union.sizeOf_spec] at hN; omega)
                    (SubA_top .bool) ⟨n, hn⟩)
              · exact SubA_unionR2 .bool e f
                  (step .bool .top f (by simp only [Ty.union.sizeOf_spec] at hN; omega)
                    (SubA_top .bool) ⟨n, hn⟩)
            | bot => simp [decSubTyBody] at hn
            | nat => simp [decSubTyBody] at hn
            | bool => simp [decSubTyBody] at hn
            | shape r => simp [decSubTyBody] at hn
        | union c d =>
          simp only [decSubTyBody, Bool.or_eq_true] at hm
          obtain ⟨hc, hd⟩ := SubA_union_left_inv hwv
          rcases hm with hm | hm
          · exact step .bool c v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hc
          · exact step .bool d v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hd
        | bot => simp [decSubTyBody] at hm
        | nat => simp [decSubTyBody] at hm
        | shape r => simp [decSubTyBody] at hm
      | shape r =>
        cases w with
        | top =>
          obtain ⟨n, hn⟩ := hwv
          cases n with
          | zero => simp [decSubTy] at hn
          | succ n =>
            rcases decSubTy_succ_inv hn with rfl | hn
            · exact SubA_top (.shape r)
            cases v with
            | top => exact SubA_top (.shape r)
            | union e f =>
              simp only [decSubTyBody, Bool.or_eq_true] at hn
              rcases hn with hn | hn
              · exact SubA_unionR1 (.shape r) e f
                  (step (.shape r) .top e (by simp only [Ty.union.sizeOf_spec] at hN; omega)
                    (SubA_top (.shape r)) ⟨n, hn⟩)
              · exact SubA_unionR2 (.shape r) e f
                  (step (.shape r) .top f (by simp only [Ty.union.sizeOf_spec] at hN; omega)
                    (SubA_top (.shape r)) ⟨n, hn⟩)
            | bot => simp [decSubTyBody] at hn
            | nat => simp [decSubTyBody] at hn
            | bool => simp [decSubTyBody] at hn
            | shape s => simp [decSubTyBody] at hn
        | union c d =>
          simp only [decSubTyBody, Bool.or_eq_true] at hm
          obtain ⟨hc, hd⟩ := SubA_union_left_inv hwv
          rcases hm with hm | hm
          · exact step (.shape r) c v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hc
          · exact step (.shape r) d v (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨m, hm⟩ hd
        | bot => simp [decSubTyBody] at hm
        | nat => simp [decSubTyBody] at hm
        | bool => simp [decSubTyBody] at hm
        | shape s =>
          cases r with
          | spread re => simp [decSubTyBody] at hm
          | simple fs fu =>
            cases s with
            | spread se => simp [decSubTyBody] at hm
            | simple gs gu =>
              simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq] at hm
              obtain ⟨⟨hnf, hng⟩, hrow1⟩ := hm
              have hsub : SubA (.shape (.simple fs fu)) (.shape (.simple gs gu)) :=
                ⟨m + 1, decSubTy_of_body (by
                  simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨hnf, hng⟩, hrow1⟩)⟩
              obtain ⟨n, hn⟩ := hwv
              cases n with
              | zero => simp [decSubTy] at hn
              | succ n =>
                rcases decSubTy_succ_inv hn with rfl | hn
                · exact hsub
                cases v with
                | top => exact SubA_top _
                | union e f =>
                  simp only [decSubTyBody, Bool.or_eq_true] at hn
                  rcases hn with hn | hn
                  · exact SubA_unionR1 _ e f
                      (step (.shape (.simple fs fu)) (.shape (.simple gs gu)) e
                        (by simp only [Ty.union.sizeOf_spec] at hN; omega) hsub ⟨n, hn⟩)
                  · exact SubA_unionR2 _ e f
                      (step (.shape (.simple fs fu)) (.shape (.simple gs gu)) f
                        (by simp only [Ty.union.sizeOf_spec] at hN; omega) hsub ⟨n, hn⟩)
                | bot => simp [decSubTyBody] at hn
                | nat => simp [decSubTyBody] at hn
                | bool => simp [decSubTyBody] at hn
                | shape sk =>
                  cases sk with
                  | spread ske => simp [decSubTyBody] at hn
                  | simple ks ku =>
                    simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq] at hn
                    obtain ⟨⟨_, hnk⟩, hrow2⟩ := hn
                    obtain ⟨K, hK⟩ := decRowFields_trans
                      (fs := fs) (fu := fu) (gs := gs) (gu := gu) (ks := ks) (ku := ku)
                      (fun l h1 h2 => step (projRaw fs fu l).ty (projRaw gs gu l).ty
                        (projRaw ks ku l).ty
                        (by
                          have a1 := projRaw_ty_sizeOf_lt fs fu l
                          have a2 := projRaw_ty_sizeOf_lt gs gu l
                          have a3 := projRaw_ty_sizeOf_lt ks ku l
                          omega) h1 h2)
                      (fun h1 h2 => step fu gu ku
                        (by
                          simp only [Ty.shape.sizeOf_spec, Row.simple.sizeOf_spec] at hN
                          omega) h1 h2)
                      ⟨m, hrow1⟩ ⟨n, hrow2⟩
                    exact ⟨K + 1, decSubTy_of_body (by
                      simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨⟨hnf, hnk⟩, hK⟩)⟩

/-! ### Completeness: `SubTy → SubA`

Every declarative rule is admissible for the algorithmic checker.  Reflexivity is
now free (`SubA_refl`, via the leading equality check); transitivity is
`SubA_trans`; the union rules are the `SubA_union*` lemmas; and `shape_sub` rebuilds
`decRowFields` from the per-label field completeness (`decRowFields_complete`). -/

/-- **Completeness:** the syntax-directed checker derives every `SubTy` fact. -/
theorem SubTy_complete {t u : Ty} (h : SubTy t u) : SubA t u := by
  refine SubTy.rec
    (motive_1 := fun a b _ => SubA a b)
    (motive_2 := fun d e _ => ∃ k, decField (decSubTy k) d e = true)
    (motive_3 := fun r p _ =>
      ∃ K, decRowFields (decSubTy K) r.fields r.unknown p.fields p.unknown = true)
    ?refl ?top ?bot ?ul ?ur ?uc ?us ?tr ?ss ?rr ?oo ?ro ?mk h
  case refl => intro t; exact SubA_refl t
  case top => intro t; exact SubA_top t
  case bot => intro t; exact SubA_bot t
  case ul => intro t u; exact SubA_unionR1 t t u (SubA_refl t)
  case ur => intro t u; exact SubA_unionR2 u t u (SubA_refl u)
  case uc =>
    intro t u
    exact SubA_unionL (SubA_unionR2 t u t (SubA_refl t)) (SubA_unionR1 u u t (SubA_refl u))
  case us => intro t u w _ _ ih1 ih2; exact SubA_unionL ih1 ih2
  case tr => intro t u w _ _ ih1 ih2; exact SubA_trans t u w ih1 ih2
  case ss =>
    intro r p _ ih3
    obtain ⟨K, hK⟩ := ih3
    exact ⟨K + 1, decSubTy_of_body (by
      simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨r.nodup, p.nodup⟩, hK⟩)⟩
  case rr =>
    intro t u _ ih1; obtain ⟨k, hk⟩ := ih1
    exact ⟨k, by simp only [decField, FieldDesc.ty]; exact hk⟩
  case oo =>
    intro t u _ ih1; obtain ⟨k, hk⟩ := ih1
    exact ⟨k, by simp only [decField, FieldDesc.ty]; exact hk⟩
  case ro =>
    intro t u _ ih1; obtain ⟨k, hk⟩ := ih1
    exact ⟨k, by simp only [decField, FieldDesc.ty]; exact hk⟩
  case mk =>
    intro r p _ ih2
    apply decRowFields_complete
    intro l
    rw [← proj_eq_projRaw r l, ← proj_eq_projRaw p l]
    exact ih2 l

/-! ### Fuel saturation and the `Decidable (SubTy)` instance

`decSubTy` succeeds at *some* fuel iff it succeeds at the canonical fuel
`sizeOf t + sizeOf u + 1` — every recursive call strictly shrinks `sizeOf t + sizeOf u`,
so that much fuel always suffices.  This makes the existential `SubA` decidable. -/

/-- A field check forces the type-level check (requiredness aside). -/
theorem decField_ty {sub : Ty → Ty → Bool} {d e : FieldDesc} (h : decField sub d e = true) :
    sub d.ty e.ty = true := by
  cases d with
  | req a => cases e with
    | req b => simpa only [decField, FieldDesc.ty] using h
    | opt b => simpa only [decField, FieldDesc.ty] using h
  | opt a => cases e with
    | req b => simp [decField] at h
    | opt b => simpa only [decField, FieldDesc.ty] using h

/-- Replace a field check's type-checker by another that still accepts the types. -/
theorem decField_sat {d e : FieldDesc} {sub sub' : Ty → Ty → Bool}
    (h : decField sub d e = true) (hB : sub' d.ty e.ty = true) : decField sub' d e = true := by
  cases d with
  | req a => cases e with
    | req b => simpa only [decField, FieldDesc.ty] using hB
    | opt b => simpa only [decField, FieldDesc.ty] using hB
  | opt a => cases e with
    | req b => simp [decField] at h
    | opt b => simpa only [decField, FieldDesc.ty] using hB

/-- Assemble `decRowFields` from a uniform per-label field success (the unknown
    bound is read off at a fresh label). -/
theorem decRowFields_of_all {sub : Ty → Ty → Bool}
    {fs : List (Label × FieldDesc)} {fu : Ty} {gs : List (Label × FieldDesc)} {gu : Ty}
    (H : ∀ l, decField sub (projRaw fs fu l) (projRaw gs gu l) = true) :
    decRowFields sub fs fu gs gu = true := by
  simp only [decRowFields, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]; intro l _; exact H l
  · obtain ⟨l₀, hl₀⟩ :=
      Infinite.exists_notMem_finset (fs.map Prod.fst ++ gs.map Prod.fst).toFinset
    rw [List.mem_toFinset, List.mem_append, not_or] at hl₀
    have := H l₀
    simpa only [projRaw, lookup_eq_none_keys fs l₀ hl₀.1, lookup_eq_none_keys gs l₀ hl₀.2,
      Option.getD_none] using this

/-- **Fuel saturation:** any success is reproduced at the canonical fuel
    `sizeOf t + sizeOf u + 1`.  Strong induction on `sizeOf t + sizeOf u`. -/
theorem decSubTy_sat : ∀ (t u : Ty), (∃ n, decSubTy n t u = true) →
    decSubTy (sizeOf t + sizeOf u + 1) t u = true := by
  suffices H : ∀ N t u, sizeOf t + sizeOf u ≤ N → (∃ n, decSubTy n t u = true) →
      decSubTy (sizeOf t + sizeOf u + 1) t u = true from fun t u h => H _ t u le_rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro t u hN hex
    have step : ∀ a b, sizeOf a + sizeOf b < N → (∃ n, decSubTy n a b = true) →
        decSubTy (sizeOf a + sizeOf b + 1) a b = true :=
      fun a b hlt => IH (sizeOf a + sizeOf b) hlt a b le_rfl
    obtain ⟨n, hn⟩ := hex
    cases n with
    | zero => simp [decSubTy] at hn
    | succ n =>
      rcases decSubTy_succ_inv hn with rfl | hn
      · exact decSubTy_refl _ _
      · cases t with
        | bot => exact decSubTy_of_body rfl
        | union a b =>
          simp only [decSubTyBody, Bool.and_eq_true] at hn
          apply decSubTy_of_body
          simp only [decSubTyBody, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · exact decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
              (step a u (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn.1⟩)
          · exact decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
              (step b u (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn.2⟩)
        | top =>
          apply decSubTy_of_body
          cases u with
          | top => rfl
          | union a b =>
            simp only [decSubTyBody, Bool.or_eq_true] at hn ⊢
            rcases hn with hn | hn
            · exact Or.inl (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step .top a (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
            · exact Or.inr (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step .top b (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
          | bot => simp [decSubTyBody] at hn
          | nat => simp [decSubTyBody] at hn
          | bool => simp [decSubTyBody] at hn
          | shape r => simp [decSubTyBody] at hn
        | nat =>
          apply decSubTy_of_body
          cases u with
          | nat => rfl
          | top => rfl
          | union a b =>
            simp only [decSubTyBody, Bool.or_eq_true] at hn ⊢
            rcases hn with hn | hn
            · exact Or.inl (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step .nat a (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
            · exact Or.inr (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step .nat b (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
          | bot => simp [decSubTyBody] at hn
          | bool => simp [decSubTyBody] at hn
          | shape r => simp [decSubTyBody] at hn
        | bool =>
          apply decSubTy_of_body
          cases u with
          | bool => rfl
          | top => rfl
          | union a b =>
            simp only [decSubTyBody, Bool.or_eq_true] at hn ⊢
            rcases hn with hn | hn
            · exact Or.inl (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step .bool a (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
            · exact Or.inr (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step .bool b (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
          | bot => simp [decSubTyBody] at hn
          | nat => simp [decSubTyBody] at hn
          | shape r => simp [decSubTyBody] at hn
        | shape r =>
          apply decSubTy_of_body
          cases u with
          | top => rfl
          | union a b =>
            simp only [decSubTyBody, Bool.or_eq_true] at hn ⊢
            rcases hn with hn | hn
            · exact Or.inl (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step (.shape r) a (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
            · exact Or.inr (decSubTy_mono_le (by simp only [Ty.union.sizeOf_spec]; omega)
                (step (.shape r) b (by simp only [Ty.union.sizeOf_spec] at hN; omega) ⟨n, hn⟩))
          | shape s =>
            cases r with
            | spread re => simp [decSubTyBody] at hn
            | simple fs fu =>
              cases s with
              | spread se => simp [decSubTyBody] at hn
              | simple gs gu =>
                simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq] at hn ⊢
                obtain ⟨⟨hnf, hng⟩, hrow⟩ := hn
                refine ⟨⟨hnf, hng⟩, ?_⟩
                apply decRowFields_of_all
                intro l
                have hfl := decRowFields_at hrow l
                have hsat := step (projRaw fs fu l).ty (projRaw gs gu l).ty
                  (by
                    have a1 := projRaw_ty_sizeOf_lt fs fu l
                    have a2 := projRaw_ty_sizeOf_lt gs gu l
                    omega) ⟨n, decField_ty hfl⟩
                exact decField_sat hfl (decSubTy_mono_le (by
                  have a1 := projRaw_ty_sizeOf_lt fs fu l
                  have a2 := projRaw_ty_sizeOf_lt gs gu l
                  omega) hsat)
          | bot => simp [decSubTyBody] at hn
          | nat => simp [decSubTyBody] at hn
          | bool => simp [decSubTyBody] at hn

/-- **`SubTy` is decidable.**  Sound + complete + saturated checker at a computable
    fuel bound.  (`noncomputable` only because `sizeOf` carries no compiled code; the
    instance is used for proofs and instance resolution, not kernel reduction.) -/
noncomputable instance instDecidableSubTy (t u : Ty) : Decidable (SubTy t u) :=
  decidable_of_iff (decSubTy (sizeOf t + sizeOf u + 1) t u = true)
    ⟨fun h => decSubTy_sound _ t u h, fun h => decSubTy_sat t u (SubTy_complete h)⟩


end Splat
