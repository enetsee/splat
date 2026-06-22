import Splat.Subrow.Corner

/-!
# Decidability of `SemSubRow`

Soundness assembly, the `Compatible`-witness completeness (`subrow_corner_complete`,
`subrow_iff`), finite corner enumeration, label finiteness, and `Decidable (SemSubRow)`.
-/

namespace Splat

/-! ### Stage 3 — completeness: realizing a corner with a `Compatible` witness -/

/-- Override a simple row's field at one label (keep-first via `normalize`). -/
def rowUpdate (R : SimpleRow) (l₀ : Label) (d : FieldDesc) : SimpleRow :=
  normalize ((l₀, d) :: R.fields) R.unknown

theorem proj_rowUpdate (R : SimpleRow) (l₀ : Label) (d : FieldDesc) (l : Label) :
    proj (rowUpdate R l₀ d) l = if l = l₀ then d else proj R l := by
  rw [rowUpdate, proj_normalize]
  by_cases h : l = l₀
  · subst h; simp
  · rw [if_neg h, List.lookup_cons, beq_eq_false_iff_ne.mpr h]; rfl

/-- `rowUpdate R l₀ d ≤ R` (as `SubField_row`) when the new field `d ≤ R`'s field at `l₀`. -/
theorem rowUpdate_le {R : SimpleRow} {l₀ : Label} {d : FieldDesc}
    (hd : SubField d (proj R l₀)) : SubField_row (rowUpdate R l₀ d) R := by
  apply SubField_row.mk; intro l
  rw [proj_rowUpdate]
  by_cases h : l = l₀
  · subst h; rw [if_pos rfl]; exact hd
  · rw [if_neg h]; exact subField_refl _

/-- `R ≤ rowUpdate R l₀ d` when `R`'s field at `l₀ ≤ d`. -/
theorem le_rowUpdate {R : SimpleRow} {l₀ : Label} {d : FieldDesc}
    (hd : SubField (proj R l₀) d) : SubField_row R (rowUpdate R l₀ d) := by
  apply SubField_row.mk; intro l
  rw [proj_rowUpdate]
  by_cases h : l = l₀
  · subst h; rw [if_pos rfl]; exact hd
  · rw [if_neg h]; exact subField_refl _

/-- **Soundness core.**  If, for every compatible `ρ` and label `l`, the per-label
    obligation holds at every assignment that pins each rigid (in the nodup list `Ts`) to
    one of the four corners `{req/opt} × {lo.ty, hi.ty}` of its box and matches `ρ`
    elsewhere, then `SemSubRow` holds.  (`box` is the per-label interval per rigid;
    `hboxing` confines `ρ`'s rigid fields — discharged by `compatible_proj`.) -/
theorem subrow_corner_sound (r s : Row) (Γ : Env) (Ts : List RowParam) (hnodup : Ts.Nodup)
    (box : Label → RowParam → FieldDesc × FieldDesc)
    (hboxing : ∀ ρ, Compatible ρ Γ → ∀ l, ∀ T ∈ Ts,
        SubField (box l T).1 (proj (ρ T) l) ∧ SubField (proj (ρ T) l) (box l T).2)
    (hcheck : ∀ ρ, Compatible ρ Γ → ∀ l (g' : RowParam → FieldDesc),
        (∀ U, U ∉ Ts → g' U = proj (ρ U) l) →
        (∀ U ∈ Ts, g' U = .req (box l U).1.ty ∨ g' U = .opt (box l U).1.ty
                  ∨ g' U = .req (box l U).2.ty ∨ g' U = .opt (box l U).2.ty) →
        SubField (rowFieldAt g' l r) (rowFieldAt g' l s)) :
    SemSubRow r s Γ := by
  apply semSubRow_of_fieldAt
  intro ρ hc l
  refine peel_all l r s (box l) Ts hnodup (fun n => proj (ρ n) l)
    (hboxing ρ hc l) ?_
  intro g' hag hcor
  refine hcheck ρ hc l g' hag ?_
  intro U hU
  rcases hcor U hU with h | h
  · rcases setTy_cases (proj (ρ U) l) (box l U).1.ty with hc1 | hc1
    · exact Or.inl (h.trans hc1)
    · exact Or.inr (Or.inl (h.trans hc1))
  · rcases setTy_cases (proj (ρ U) l) (box l U).2.ty with hc2 | hc2
    · exact Or.inr (Or.inr (Or.inl (h.trans hc2)))
    · exact Or.inr (Or.inr (Or.inr (h.trans hc2)))

/-- **Completeness core.**  Under well-formed (ground, consistent) bounds, `SemSubRow`
    forces the obligation at every in-box corner: the corner is realized by a `Compatible`
    witness `ρ` (each rigid an `ub`-row overridden to the corner field at `l₀`). -/
theorem subrow_corner_complete (r s : Row) (Γ : Env) (Ts : List RowParam)
    (box : Label → RowParam → FieldDesc × FieldDesc) (ρ₀ : GEnv)
    (hbox : ∀ l T lb ub, Γ.lookup T = some (lb, ub) →
        box l T = (proj (evalRow ρ₀ lb) l, proj (evalRow ρ₀ ub) l))
    (hground : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ ρ,
        evalRow ρ lb = evalRow ρ₀ lb ∧ evalRow ρ ub = evalRow ρ₀ ub)
    (hconsist : ∀ T lb ub, Γ.lookup T = some (lb, ub) →
        SubField_row (evalRow ρ₀ lb) (evalRow ρ₀ ub))
    (hrelr : ∀ n es, r = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hrels : ∀ n es, s = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hsem : SemSubRow r s Γ)
    (l₀ : Label) (c : RowParam → FieldDesc)
    (hcbox : ∀ T ∈ Ts, SubField (box l₀ T).1 (c T) ∧ SubField (c T) (box l₀ T).2) :
    SubField (rowFieldAt c l₀ r) (rowFieldAt c l₀ s) := by
  classical
  set ub : RowParam → SimpleRow :=
    fun T => match Γ.lookup T with | some (_, u) => evalRow ρ₀ u | none => emptyRow with hub
  set cf : RowParam → FieldDesc := fun T => if T ∈ Ts then c T else proj (ub T) l₀ with hcf
  set ρc : GEnv := fun T => rowUpdate (ub T) l₀ (cf T) with hρc
  have hubT : ∀ T lb u, Γ.lookup T = some (lb, u) → ub T = evalRow ρ₀ u := by
    intro T lb u he; simp only [hub, he]
  have hcompat : Compatible ρc Γ := by
    intro T lb u he
    obtain ⟨hgl, hgu⟩ := hground T lb u he ρc
    rw [hgl, hgu]
    have hubeq := hubT T lb u he
    have hcons := hconsist T lb u he
    refine ⟨?_, ?_⟩
    · apply SubField_row.mk; intro l
      simp only [hρc, proj_rowUpdate]
      by_cases hl : l = l₀
      · rw [if_pos hl, hl]
        by_cases hT : T ∈ Ts
        · rw [hcf]; simp only [hT, if_true]
          have h1 := (hcbox T hT).1; rw [hbox l₀ T lb u he] at h1; exact h1
        · rw [hcf]; simp only [hT, if_false, hubeq]; exact hcons.at l₀
      · rw [if_neg hl, hubeq]; exact hcons.at l
    · simp only [hρc]
      rw [← hubeq]
      apply rowUpdate_le
      by_cases hT : T ∈ Ts
      · rw [hcf]; simp only [hT, if_true]
        have h2 := (hcbox T hT).2; rw [hbox l₀ T lb u he] at h2; rw [hubeq]; exact h2
      · rw [hcf]; simp only [hT, if_false]; exact subField_refl _
  have key := (hsem ρc hcompat).at l₀
  rw [← rowFieldAt_eval ρc l₀ r, ← rowFieldAt_eval ρc l₀ s] at key
  have hagree : ∀ (t : Row), (∀ n es, t = .spread es → (.rowparam n) ∈ es → n ∈ Ts) →
      rowFieldAt (fun n => proj (ρc n) l₀) l₀ t = rowFieldAt c l₀ t := by
    intro t hrel
    refine rowFieldAt_congr t (fun n es ht hn => ?_)
    have hn' : n ∈ Ts := hrel n es ht hn
    simp only [hρc, proj_rowUpdate, hcf, hn', if_true]
  rw [hagree r hrelr, hagree s hrels] at key
  exact key

/-! ### Stage 3 — label finiteness (R1) toward a `Decidable` instance -/

/-- The explicit labels of a row (keys of its simple/inline field lists). -/
def labelsOf : Row → List Label
  | .simple fs _ => fs.map Prod.fst
  | .spread elems => elems.flatMap
      (fun e => match e with | .simpleElem fs _ => fs.map Prod.fst | .rowparam _ => [])

theorem proj_normalize_absent {fs : List (Label × FieldDesc)} {u : Ty} {l : Label}
    (h : l ∉ fs.map Prod.fst) : proj (normalize fs u) l = .opt u := by
  rw [proj_normalize, lookup_eq_none_keys fs l h]

theorem elemFieldAt_absent_eq {a : RowParam → FieldDesc} {l l' : Label} {e : SpreadElem}
    (hl : l ∉ (match e with | .simpleElem fs _ => fs.map Prod.fst | .rowparam _ => []))
    (hl' : l' ∉ (match e with | .simpleElem fs _ => fs.map Prod.fst | .rowparam _ => [])) :
    elemFieldAt a l e = elemFieldAt a l' e := by
  cases e with
  | rowparam n => rfl
  | simpleElem fs u =>
    simp only [elemFieldAt]
    rw [proj_normalize_absent hl, proj_normalize_absent hl']

theorem foldl_mergeField_funeq {F G : SpreadElem → FieldDesc} :
    ∀ (es : List SpreadElem) {i : FieldDesc}, (∀ e ∈ es, F e = G e) →
      es.foldl (fun acc e => mergeField acc (F e)) i
        = es.foldl (fun acc e => mergeField acc (G e)) i
  | [], _, _ => rfl
  | e :: es, i, h => by
    simp only [List.foldl_cons, h e List.mem_cons_self]
    exact foldl_mergeField_funeq es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- `rowFieldAt` is the same at any two labels both absent from the row's explicit labels. -/
theorem rowFieldAt_absent_eq {a : RowParam → FieldDesc} {l l' : Label} :
    ∀ (r : Row), l ∉ labelsOf r → l' ∉ labelsOf r → rowFieldAt a l r = rowFieldAt a l' r
  | .simple fs u, hl, hl' => by
    show proj (normalize fs u) l = proj (normalize fs u) l'
    rw [proj_normalize_absent hl, proj_normalize_absent hl']
  | .spread elems, hl, hl' => by
    cases elems with
    | nil => rfl
    | cons e es =>
      have hmem : ∀ (x : SpreadElem), x ∈ e :: es →
          l ∉ (match x with | .simpleElem fs _ => fs.map Prod.fst | .rowparam _ => []) ∧
          l' ∉ (match x with | .simpleElem fs _ => fs.map Prod.fst | .rowparam _ => []) := by
        intro x hx
        constructor <;>
        · intro hc
          first
          | exact hl (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
          | exact hl' (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
      show es.foldl (fun acc e => mergeField acc (elemFieldAt a l e)) (elemFieldAt a l e)
        = es.foldl (fun acc e => mergeField acc (elemFieldAt a l' e)) (elemFieldAt a l' e)
      rw [elemFieldAt_absent_eq (hmem e List.mem_cons_self).1 (hmem e List.mem_cons_self).2]
      exact foldl_mergeField_funeq es
        (fun e' he' => elemFieldAt_absent_eq (hmem e' (List.mem_cons_of_mem _ he')).1
          (hmem e' (List.mem_cons_of_mem _ he')).2)

/-! ### Stage 3 — finite enumeration toward a `Decidable` instance -/

/-- The (in-box) corner fields of a rigid's interval at a label: the four `{req/opt} ×
    {lo.ty, hi.ty}` candidates filtered to those actually inside the box. -/
noncomputable def rigidCorners (box : Label → RowParam → FieldDesc × FieldDesc)
    (l : Label) (U : RowParam) : List FieldDesc :=
  [FieldDesc.req (box l U).1.ty, .opt (box l U).1.ty, .req (box l U).2.ty, .opt (box l U).2.ty].filter
    (fun d => decide (SubField (box l U).1 d ∧ SubField d (box l U).2))

theorem mem_rigidCorners {box l U d} (h : d ∈ rigidCorners box l U) :
    SubField (box l U).1 d ∧ SubField d (box l U).2 := by
  rw [rigidCorners, List.mem_filter] at h
  exact of_decide_eq_true h.2

/-- All assignments pinning each rigid in `Ts` to one of its corners (others `= dflt`). -/
noncomputable def cornerAssigns (box : Label → RowParam → FieldDesc × FieldDesc) (l : Label)
    (dflt : RowParam → FieldDesc) : List RowParam → List (RowParam → FieldDesc)
  | [] => [dflt]
  | U :: Us => (cornerAssigns box l dflt Us).flatMap
      (fun a => (rigidCorners box l U).map (fun d => Function.update a U d))

theorem mem_cornerAssigns {box l dflt} :
    ∀ (Ts : List RowParam), Ts.Nodup → ∀ (a : RowParam → FieldDesc),
      a ∈ cornerAssigns box l dflt Ts ↔
        ((∀ U ∈ Ts, a U ∈ rigidCorners box l U) ∧ (∀ U, U ∉ Ts → a U = dflt U))
  | [], _, a => by
    simp only [cornerAssigns, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by simp, fun _ _ => rfl⟩
    · rintro ⟨_, h2⟩; funext U; exact h2 U (by simp)
  | U :: Us, hnodup, a => by
    have hUnotin : U ∉ Us := (List.nodup_cons.mp hnodup).1
    have hnodup' : Us.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [cornerAssigns, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a', ha', d, hd, rfl⟩
      rw [mem_cornerAssigns Us hnodup' a'] at ha'
      refine ⟨fun V hV => ?_, fun V hV => ?_⟩
      · rcases List.mem_cons.mp hV with rfl | hV
        · rw [Function.update_self]; exact hd
        · have hVneU : V ≠ U := fun h => hUnotin (h ▸ hV)
          rw [Function.update_of_ne hVneU]; exact ha'.1 V hV
      · rw [List.mem_cons, not_or] at hV
        rw [Function.update_of_ne hV.1]; exact ha'.2 V hV.2
    · rintro ⟨hcor, hdflt⟩
      refine ⟨Function.update a U (dflt U), ?_, a U, hcor U List.mem_cons_self, ?_⟩
      · rw [mem_cornerAssigns Us hnodup']
        refine ⟨fun V hV => ?_, fun V hV => ?_⟩
        · have hVneU : V ≠ U := fun h => hUnotin (h ▸ hV)
          rw [Function.update_of_ne hVneU]; exact hcor V (List.mem_cons_of_mem _ hV)
        · by_cases hVU : V = U
          · subst hVU; rw [Function.update_self]
          · rw [Function.update_of_ne hVU]
            exact hdflt V (by rw [List.mem_cons, not_or]; exact ⟨hVU, hV⟩)
      · funext V
        by_cases hVU : V = U
        · subst hVU; rw [Function.update_self]
        · rw [Function.update_of_ne hVU, Function.update_of_ne hVU]

/-- A corner field `(d.req, t)` with `lo.ty ≤ t ≤ hi.ty` lies in the box `[lo, hi]`. -/
theorem setTy_in_box {lo hi d : FieldDesc} (h1 : SubField lo d) (h2 : SubField d hi) {t : Ty}
    (ht1 : SubTy lo.ty t) (ht2 : SubTy t hi.ty) :
    SubField lo (d.setTy t) ∧ SubField (d.setTy t) hi := by
  cases d with
  | req dt =>
    cases h1
    cases h2 with
    | req_req _ _ _ => exact ⟨SubField.req_req _ _ ht1, SubField.req_req _ _ ht2⟩
    | req_opt _ _ _ => exact ⟨SubField.req_req _ _ ht1, SubField.req_opt _ _ ht2⟩
  | opt dt =>
    cases h2
    cases h1 with
    | opt_opt _ _ _ => exact ⟨SubField.opt_opt _ _ ht1, SubField.opt_opt _ _ ht2⟩
    | req_opt _ _ _ => exact ⟨SubField.req_opt _ _ ht1, SubField.opt_opt _ _ ht2⟩

theorem mem_rigidCorners_lo {box l U} {d : FieldDesc}
    (h1 : SubField (box l U).1 d) (h2 : SubField d (box l U).2) :
    (d.setTy (box l U).1.ty) ∈ rigidCorners box l U := by
  rw [rigidCorners, List.mem_filter]
  refine ⟨?_, decide_eq_true (setTy_in_box h1 h2 (SubTy.refl _) (subField_ty (subField_trans h1 h2)))⟩
  rcases setTy_cases d (box l U).1.ty with h | h <;> rw [h] <;> simp

theorem mem_rigidCorners_hi {box l U} {d : FieldDesc}
    (h1 : SubField (box l U).1 d) (h2 : SubField d (box l U).2) :
    (d.setTy (box l U).2.ty) ∈ rigidCorners box l U := by
  rw [rigidCorners, List.mem_filter]
  refine ⟨?_, decide_eq_true (setTy_in_box h1 h2 (subField_ty (subField_trans h1 h2)) (SubTy.refl _))⟩
  rcases setTy_cases d (box l U).2.ty with h | h <;> rw [h] <;> simp

/-- `cornerAssigns` depends only on `box` at the rigids of `Ts`. -/
theorem cornerAssigns_congr {box box' : Label → RowParam → FieldDesc × FieldDesc} {l l' dflt} :
    ∀ (Ts : List RowParam), (∀ U ∈ Ts, box l U = box' l' U) →
      cornerAssigns box l dflt Ts = cornerAssigns box' l' dflt Ts
  | [], _ => rfl
  | U :: Us, h => by
    simp only [cornerAssigns]
    rw [cornerAssigns_congr Us (fun V hV => h V (List.mem_cons_of_mem _ hV))]
    have : rigidCorners box l U = rigidCorners box' l' U := by
      rw [rigidCorners, rigidCorners, h U List.mem_cons_self]
    rw [this]

/-- The labels appearing in the bound rows of the rigids in `Ts`. -/
def boundLabels (Γ : Env) (ρ₀ : GEnv) (Ts : List RowParam) : List Label :=
  Ts.flatMap (fun U => match Γ.lookup U with
    | some (lb, ub) => (evalRow ρ₀ lb).fields.map Prod.fst ++ (evalRow ρ₀ ub).fields.map Prod.fst
    | none => [])

/-- The box is constant across labels absent from the bound labels (for rigids in `Γ`). -/
theorem box_absent {Γ : Env} {ρ₀ : GEnv} {Ts : List RowParam}
    {box : Label → RowParam → FieldDesc × FieldDesc}
    (hbox : ∀ l T lb ub, Γ.lookup T = some (lb, ub) →
        box l T = (proj (evalRow ρ₀ lb) l, proj (evalRow ρ₀ ub) l))
    (hTsΓ : ∀ U ∈ Ts, ∃ lb ub, Γ.lookup U = some (lb, ub)) {l l' : Label}
    (hl : l ∉ boundLabels Γ ρ₀ Ts) (hl' : l' ∉ boundLabels Γ ρ₀ Ts) :
    ∀ U ∈ Ts, box l U = box l' U := by
  intro U hU
  obtain ⟨lb, ub, he⟩ := hTsΓ U hU
  have hmemlb : ∀ {x : Label}, x ∈ (evalRow ρ₀ lb).fields.map Prod.fst → x ∈ boundLabels Γ ρ₀ Ts :=
    fun hc => List.mem_flatMap.mpr ⟨U, hU, by simp only [he]; exact List.mem_append_left _ hc⟩
  have hmemub : ∀ {x : Label}, x ∈ (evalRow ρ₀ ub).fields.map Prod.fst → x ∈ boundLabels Γ ρ₀ Ts :=
    fun hc => List.mem_flatMap.mpr ⟨U, hU, by simp only [he]; exact List.mem_append_right _ hc⟩
  rw [hbox l U lb ub he, hbox l' U lb ub he,
    proj_not_mem _ l (fun hc => hl (hmemlb hc)), proj_not_mem _ l' (fun hc => hl' (hmemlb hc)),
    proj_not_mem _ l (fun hc => hl (hmemub hc)), proj_not_mem _ l' (fun hc => hl' (hmemub hc))]

/-- **Per-label finite reduction (R2).**  At a label, the finite `cornerAssigns` check is
    equivalent to the `∀`-over-in-box-`c` check (soundness via `peel_all`, with relevance
    folding the `outside-Ts` values into the default). -/
theorem perLabel_iff (r s : Row) (Ts : List RowParam) (hnodup : Ts.Nodup)
    (hrelr : ∀ n es, r = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hrels : ∀ n es, s = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (box : Label → RowParam → FieldDesc × FieldDesc) (l : Label) :
    (∀ a ∈ cornerAssigns box l (fun _ => .opt .bot) Ts,
        SubField (rowFieldAt a l r) (rowFieldAt a l s)) ↔
      (∀ c : RowParam → FieldDesc,
        (∀ U ∈ Ts, SubField (box l U).1 (c U) ∧ SubField (c U) (box l U).2) →
        SubField (rowFieldAt c l r) (rowFieldAt c l s)) := by
  constructor
  · intro hfin c hcbox
    refine peel_all l r s (box l) Ts hnodup c hcbox ?_
    intro g' _ hcor
    set a : RowParam → FieldDesc := fun V => if V ∈ Ts then g' V else FieldDesc.opt .bot with ha
    have hamem : a ∈ cornerAssigns box l (fun _ => .opt .bot) Ts := by
      rw [mem_cornerAssigns Ts hnodup]
      refine ⟨fun U hU => ?_, fun U hU => ?_⟩
      · simp only [ha]; rw [if_pos hU]
        obtain ⟨hb1, hb2⟩ := hcbox U hU
        rcases hcor U hU with h | h
        · rw [h]; exact mem_rigidCorners_lo hb1 hb2
        · rw [h]; exact mem_rigidCorners_hi hb1 hb2
      · simp only [ha]; rw [if_neg hU]
    have heqr : rowFieldAt g' l r = rowFieldAt a l r :=
      rowFieldAt_congr r (fun n es ht hn => by simp only [ha]; rw [if_pos (hrelr n es ht hn)])
    have heqs : rowFieldAt g' l s = rowFieldAt a l s :=
      rowFieldAt_congr s (fun n es ht hn => by simp only [ha]; rw [if_pos (hrels n es ht hn)])
    rw [heqr, heqs]
    exact hfin a hamem
  · intro hRHS a hamem
    rw [mem_cornerAssigns Ts hnodup] at hamem
    exact hRHS a (fun U hU => mem_rigidCorners (hamem.1 U hU))

/-- **Stage 3 main theorem.**  `SemSubRow` is equivalent to the per-label, per-rigid
    box-corner check.  Soundness via `peel_all` (every `Compatible ρ` is covered by the
    corners); completeness via `subrow_corner_complete` (every in-box corner is realized
    by a `Compatible` witness).  Well-formedness: `≤1` rigid occurrence; `Ts` nodup and
    ⊇ the rigids of `r`/`s`; bounds ground and consistent. -/
theorem subrow_iff (r s : Row) (Γ : Env) (Ts : List RowParam) (hnodup : Ts.Nodup)
    (box : Label → RowParam → FieldDesc × FieldDesc) (ρ₀ : GEnv)
    (hbox : ∀ l T lb ub, Γ.lookup T = some (lb, ub) →
        box l T = (proj (evalRow ρ₀ lb) l, proj (evalRow ρ₀ ub) l))
    (hground : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ ρ,
        evalRow ρ lb = evalRow ρ₀ lb ∧ evalRow ρ ub = evalRow ρ₀ ub)
    (hconsist : ∀ T lb ub, Γ.lookup T = some (lb, ub) →
        SubField_row (evalRow ρ₀ lb) (evalRow ρ₀ ub))
    (hrelr : ∀ n es, r = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hrels : ∀ n es, s = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hboxing : ∀ ρ, Compatible ρ Γ → ∀ l, ∀ T ∈ Ts,
        SubField (box l T).1 (proj (ρ T) l) ∧ SubField (proj (ρ T) l) (box l T).2) :
    SemSubRow r s Γ ↔
      (∀ l (c : RowParam → FieldDesc),
        (∀ U ∈ Ts, SubField (box l U).1 (c U) ∧ SubField (c U) (box l U).2) →
        SubField (rowFieldAt c l r) (rowFieldAt c l s)) := by
  constructor
  · intro hsem l c hc
    exact subrow_corner_complete r s Γ Ts box ρ₀ hbox hground hconsist hrelr hrels hsem l c hc
  · intro hcheck
    apply semSubRow_of_fieldAt
    intro ρ hcompat l
    refine peel_all l r s (box l) Ts hnodup (fun n => proj (ρ n) l)
      (hboxing ρ hcompat l) ?_
    intro g' _ hcor
    refine hcheck l g' (fun U hU => ?_)
    obtain ⟨hb1, hb2⟩ := hboxing ρ hcompat l U hU
    have hty : SubTy (box l U).1.ty (box l U).2.ty := subField_ty (subField_trans hb1 hb2)
    rcases hcor U hU with h | h
    · rw [h]; exact setTy_in_box hb1 hb2 (SubTy.refl _) hty
    · rw [h]; exact setTy_in_box hb1 hb2 hty (SubTy.refl _)

/-- **`SemSubRow` ↔ the per-label finite corner check** (composing `subrow_iff` with the
    per-label finite reduction `perLabel_iff`).  The per-label check is decidable; only the
    `∀ label` quantifier remains for a full `Decidable` instance. -/
theorem subrow_iff_finite (r s : Row) (Γ : Env) (Ts : List RowParam) (hnodup : Ts.Nodup)
    (box : Label → RowParam → FieldDesc × FieldDesc) (ρ₀ : GEnv)
    (hbox : ∀ l T lb ub, Γ.lookup T = some (lb, ub) →
        box l T = (proj (evalRow ρ₀ lb) l, proj (evalRow ρ₀ ub) l))
    (hground : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ ρ,
        evalRow ρ lb = evalRow ρ₀ lb ∧ evalRow ρ ub = evalRow ρ₀ ub)
    (hconsist : ∀ T lb ub, Γ.lookup T = some (lb, ub) →
        SubField_row (evalRow ρ₀ lb) (evalRow ρ₀ ub))
    (hrelr : ∀ n es, r = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hrels : ∀ n es, s = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hboxing : ∀ ρ, Compatible ρ Γ → ∀ l, ∀ T ∈ Ts,
        SubField (box l T).1 (proj (ρ T) l) ∧ SubField (proj (ρ T) l) (box l T).2) :
    SemSubRow r s Γ ↔
      (∀ l, ∀ a ∈ cornerAssigns box l (fun _ => .opt .bot) Ts,
        SubField (rowFieldAt a l r) (rowFieldAt a l s)) := by
  rw [subrow_iff r s Γ Ts hnodup box ρ₀ hbox hground hconsist hrelr hrels hboxing]
  exact forall_congr' (fun l => (perLabel_iff r s Ts hnodup hrelr hrels box l).symm)

/-- **`SemSubRow` ↔ a fully finite check** over a finite label list (R1): the relevant
    labels of `r`, `s`, the bounds, plus one fresh label (which covers all absent ones).
    The RHS is decidable, giving `Decidable (SemSubRow)`. -/
theorem subrow_iff_finiteList (r s : Row) (Γ : Env) (Ts : List RowParam) (hnodup : Ts.Nodup)
    (box : Label → RowParam → FieldDesc × FieldDesc) (ρ₀ : GEnv)
    (hbox : ∀ l T lb ub, Γ.lookup T = some (lb, ub) →
        box l T = (proj (evalRow ρ₀ lb) l, proj (evalRow ρ₀ ub) l))
    (hground : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ ρ,
        evalRow ρ lb = evalRow ρ₀ lb ∧ evalRow ρ ub = evalRow ρ₀ ub)
    (hconsist : ∀ T lb ub, Γ.lookup T = some (lb, ub) →
        SubField_row (evalRow ρ₀ lb) (evalRow ρ₀ ub))
    (hrelr : ∀ n es, r = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hrels : ∀ n es, s = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hboxing : ∀ ρ, Compatible ρ Γ → ∀ l, ∀ T ∈ Ts,
        SubField (box l T).1 (proj (ρ T) l) ∧ SubField (proj (ρ T) l) (box l T).2)
    (hTsΓ : ∀ U ∈ Ts, ∃ lb ub, Γ.lookup U = some (lb, ub)) :
    SemSubRow r s Γ ↔
      ∀ l ∈ (Classical.choose (Infinite.exists_notMem_finset
                (labelsOf r ++ labelsOf s ++ boundLabels Γ ρ₀ Ts).toFinset)) ::
              (labelsOf r ++ labelsOf s ++ boundLabels Γ ρ₀ Ts),
        ∀ a ∈ cornerAssigns box l (fun _ => .opt .bot) Ts,
          SubField (rowFieldAt a l r) (rowFieldAt a l s) := by
  set R := labelsOf r ++ labelsOf s ++ boundLabels Γ ρ₀ Ts with hR
  set fresh := Classical.choose (Infinite.exists_notMem_finset R.toFinset) with hfreshdef
  have hfresh : fresh ∉ R := by
    have := Classical.choose_spec (Infinite.exists_notMem_finset R.toFinset)
    rwa [List.mem_toFinset] at this
  -- per-label predicate equality for labels both absent from R
  have Peq : ∀ {x y : Label}, x ∉ R → y ∉ R →
      ((∀ a ∈ cornerAssigns box x (fun _ => .opt .bot) Ts,
          SubField (rowFieldAt a x r) (rowFieldAt a x s)) ↔
       (∀ a ∈ cornerAssigns box y (fun _ => .opt .bot) Ts,
          SubField (rowFieldAt a y r) (rowFieldAt a y s))) := by
    intro x y hx hy
    have hxr : x ∉ labelsOf r := fun hc => hx (List.mem_append_left _ (List.mem_append_left _ hc))
    have hyr : y ∉ labelsOf r := fun hc => hy (List.mem_append_left _ (List.mem_append_left _ hc))
    have hxs : x ∉ labelsOf s := fun hc => hx (List.mem_append_left _ (List.mem_append_right _ hc))
    have hys : y ∉ labelsOf s := fun hc => hy (List.mem_append_left _ (List.mem_append_right _ hc))
    have hxb : x ∉ boundLabels Γ ρ₀ Ts := fun hc => hx (List.mem_append_right _ hc)
    have hyb : y ∉ boundLabels Γ ρ₀ Ts := fun hc => hy (List.mem_append_right _ hc)
    rw [cornerAssigns_congr Ts (box_absent hbox hTsΓ hxb hyb)]
    constructor
    · intro h a ha
      rw [← rowFieldAt_absent_eq r hxr hyr, ← rowFieldAt_absent_eq s hxs hys]; exact h a ha
    · intro h a ha
      rw [rowFieldAt_absent_eq r hxr hyr, rowFieldAt_absent_eq s hxs hys]; exact h a ha
  rw [subrow_iff_finite r s Γ Ts hnodup box ρ₀ hbox hground hconsist hrelr hrels hboxing]
  constructor
  · intro h l _; exact h l
  · intro h l
    by_cases hlR : l ∈ R
    · exact h l (List.mem_cons_of_mem _ hlR)
    · rw [Peq hlR hfresh]
      exact h fresh List.mem_cons_self

/-- **`SemSubRow` is decidable** (under the stated well-formedness) — the runnable
    decision procedure: check the finite corner assignments over the finite label list. -/
noncomputable instance decidableSemSubRow (r s : Row) (Γ : Env) (Ts : List RowParam)
    (hnodup : Ts.Nodup)
    (box : Label → RowParam → FieldDesc × FieldDesc) (ρ₀ : GEnv)
    (hbox : ∀ l T lb ub, Γ.lookup T = some (lb, ub) →
        box l T = (proj (evalRow ρ₀ lb) l, proj (evalRow ρ₀ ub) l))
    (hground : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ ρ,
        evalRow ρ lb = evalRow ρ₀ lb ∧ evalRow ρ ub = evalRow ρ₀ ub)
    (hconsist : ∀ T lb ub, Γ.lookup T = some (lb, ub) →
        SubField_row (evalRow ρ₀ lb) (evalRow ρ₀ ub))
    (hrelr : ∀ n es, r = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hrels : ∀ n es, s = .spread es → (.rowparam n) ∈ es → n ∈ Ts)
    (hboxing : ∀ ρ, Compatible ρ Γ → ∀ l, ∀ T ∈ Ts,
        SubField (box l T).1 (proj (ρ T) l) ∧ SubField (proj (ρ T) l) (box l T).2)
    (hTsΓ : ∀ U ∈ Ts, ∃ lb ub, Γ.lookup U = some (lb, ub)) :
    Decidable (SemSubRow r s Γ) :=
  decidable_of_iff _
    (subrow_iff_finiteList r s Γ Ts hnodup box ρ₀ hbox hground hconsist
      hrelr hrels hboxing hTsΓ).symm

end Splat
