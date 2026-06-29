import Splat.Subrow.CoupledComplete

/-!
# Liveness and the free-single-side corner optimization

The coupled decision (`CoupledComplete.lean` §63) checks the *full* `rigidCorners` (up to four per
parameter) over *every* mentioned parameter.  The implementation (`splat.ml`, `corners_for`) checks
far fewer corners; this file begins proving those cuts faithful.

The first cut is **liveness** (`Row.live_spread_at`): at a given label, only the spread parameters
occurring to the right of a *definite* `Req` masker can reach the projection — a `Req` field overrides
everything to its left under the rightmost-wins merge, so anything left of one is masked.  The
implementation enumerates only the live parameters; everything else is irrelevant.

We model that exactly: `defMaskerElem` is a spread element that forces `Req` regardless of the
assignment (the bottom row `⊥`, or an inline simple row whose projection is `Req`); `LiveAt` collects
a spread `rigid α` only when no such masker lies to its right; and `splatFieldAt_irrel` proves a
parameter that is not live at a label cannot change that label's field.  This is the masking
refinement of the relevance lemma (§28): there a parameter was irrelevant when *unmentioned*, here it
is irrelevant when *masked* even if mentioned.

The nested splat-shape spread element (`spread (shape (splat …))`) cannot occur in canonical input —
`canon` flattens it (`collapseSpread`) and the implementation's scan treats it as opaque — so it is
excluded here by a flatness side-condition `NoNestedSplat`.
-/

namespace Splat

/- ---------------------------------------------------------------------------------------------- -/
/- ## 64. Definite maskers and liveness                                                            -/
/- ---------------------------------------------------------------------------------------------- -/

/-- A spread element that forces a `Req` field at `l` *no matter the assignment* — so it masks every
    contribution to its left under the rightmost-wins fold.  Mirrors the maskers `Row.live_spread_at`
    stops at: the bottom row (always `Req ⊥`) and an inline simple row whose projection is `Req`.  A
    spread `rigid` is never a definite masker — its requiredness depends on the assignment. -/
def defMaskerElem (l : Option Label) : SplatElem → Bool
  | .spread .bot                    => true
  | .spread (.shape (.simple fs u)) => (projOpt (normalize fs u) l).isReq
  | _                               => false

/-- Whether a list of spread elements contains a definite masker at `l`.  The fold's running
    accumulator is discarded once a definite masker is reached, so the elements left of one cannot
    reach the projection. -/
def defMasks (l : Option Label) : List SplatElem → Bool
  | []      => false
  | e :: es => defMaskerElem l e || defMasks l es

/-- Parameter `α` is **live** at `l` among the spread elements: it occurs as a spread `rigid α` with
    no definite masker to its right (the elements right of `e` are exactly the tail, since the fold
    merges left-to-right and a rightward `Req` masks the left).  Mirrors `Row.live_spread_at`, which
    scans right-to-left collecting spread `rigid`s until the first definite masker. -/
def LiveAt (l : Option Label) (α : Ty_param) : List SplatElem → Prop
  | []      => False
  | e :: es => LiveAt l α es ∨ (e = .spread (.rigid α) ∧ defMasks l es = false)

/-- A row's live parameters at `l`: a simple row has none (it has no spread parameters); a splat
    row's are its elements'.  Mirrors the spread structure of `rowMentions` (§28). -/
def RowLiveAt (l : Option Label) (α : Ty_param) : Row → Prop
  | .simple _ _ => False
  | .splat es   => LiveAt l α es

/-- No spread element is a nested splat shape `spread (shape (splat …))`.  `canon` flattens such
    elements away (`collapseSpread`), so canonical input always satisfies this; it lets the liveness
    scan treat every element as either a parameter, a definite masker, or assignment-independent. -/
def NoNestedSplat : List SplatElem → Prop
  | []      => True
  | e :: es => (∀ es', e ≠ .spread (.shape (.splat es'))) ∧ NoNestedSplat es

/-- A row carries no nested splat shape at spread position. -/
def RowNoNested : Row → Prop
  | .simple _ _ => True
  | .splat es   => NoNestedSplat es

/- ---------------------------------------------------------------------------------------------- -/
/- ## 65. A non-live parameter cannot change the label's field                                     -/
/- ---------------------------------------------------------------------------------------------- -/

/-- A `Req` field on the right of a merge overrides the left accumulator entirely (the masking step). -/
theorem mergeField_req (acc : FieldDesc) (t : Base) : mergeField acc (.req t) = .req t := rfl

/-- The fold over `es` is unchanged when the assignment moves only at a non-live `α`, even starting
    from different accumulators — provided the two accumulators are either equal or about to be
    discarded by a definite masker (`defMasks l es`).  The accumulator-relation is what carries the
    masking through the induction: once a definite masker is reached the differing accumulators are
    overwritten, and beyond it the surviving elements do not depend on `α` (it is not live there). -/
theorem splatFoldAt_irrel {g g' : Ty_param → FieldDesc} {α : Ty_param} {l : Option Label}
    (hag : ∀ β, β ≠ α → g β = g' β) :
    ∀ (es : List SplatElem), NoNestedSplat es → ¬ LiveAt l α es →
      ∀ acc acc' : FieldDesc, (acc = acc' ∨ defMasks l es = true) →
        splatFoldAt g l es acc = splatFoldAt g' l es acc' := by
  intro es
  induction es with
  | nil =>
    -- empty fold returns the accumulator; `defMasks l [] = false`, so the two accumulators are equal
    intro _ _ acc acc' hcc
    rcases hcc with rfl | hdm
    case inl => rfl
    case inr => exact Bool.noConfusion hdm
  | cons e es ih =>
    intro hflat hlive acc acc' hcc
    -- one fold step merges `e`'s field into each accumulator, then recurses on the tail
    show splatFoldAt g l es (mergeField acc (elemFieldAt g l e))
       = splatFoldAt g' l es (mergeField acc' (elemFieldAt g' l e))
    -- the new accumulators are again equal-or-about-to-be-masked; the case analysis on `e` supplies it
    have hdisj : mergeField acc (elemFieldAt g l e) = mergeField acc' (elemFieldAt g' l e)
        ∨ defMasks l es = true := by
      cases e with
      | spread b =>
        cases b with
        | rigid β =>
          by_cases hβ : β = α
          case pos =>
            -- `e = spread (rigid α)`: not being live forces a definite masker in the tail
            subst hβ
            right
            by_contra hne
            have hfalse : defMasks l es = false := by
              cases hd : defMasks l es with
              | false => rfl
              | true  => exact absurd hd hne
            exact hlive (Or.inr ⟨rfl, hfalse⟩)
          case neg =>
            -- `β ≠ α`: the element's field is `g β = g' β`, so equality survives a masker-free tail
            have hgb : g β = g' β := hag β hβ
            rcases hcc with hac | hdm
            case inl =>
              left
              show mergeField acc (g β) = mergeField acc' (g' β)
              rw [hac, hgb]
            case inr =>
              -- `e` is not a masker, so a masker in `e :: es` lies in `es`
              right; exact hdm
        | bot =>
          -- definite masker: `Req ⊥` overrides both accumulators identically
          left
          show mergeField acc (FieldDesc.req .bot) = mergeField acc' (FieldDesc.req .bot)
          rw [mergeField_req, mergeField_req]
        | top =>
          -- assignment-independent, not a masker
          rcases hcc with hac | hdm
          case inl => left; show mergeField acc (FieldDesc.opt .bot) = mergeField acc' (FieldDesc.opt .bot); rw [hac]
          case inr => right; exact hdm
        | prim p =>
          rcases hcc with hac | hdm
          case inl => left; show mergeField acc (FieldDesc.opt .bot) = mergeField acc' (FieldDesc.opt .bot); rw [hac]
          case inr => right; exact hdm
        | union a b =>
          rcases hcc with hac | hdm
          case inl => left; show mergeField acc (FieldDesc.opt .bot) = mergeField acc' (FieldDesc.opt .bot); rw [hac]
          case inr => right; exact hdm
        | shape row =>
          cases row with
          | simple fs u =>
            -- assignment-independent; whether it masks depends on its projection's requiredness
            cases hf : projOpt (normalize fs u) l with
            | req t =>
              -- definite masker: `Req t` overrides both accumulators identically
              left
              show mergeField acc (projOpt (normalize fs u) l) = mergeField acc' (projOpt (normalize fs u) l)
              rw [hf, mergeField_req, mergeField_req]
            | opt t =>
              -- not a masker
              rcases hcc with hac | hdm
              case inl =>
                left
                show mergeField acc (projOpt (normalize fs u) l) = mergeField acc' (projOpt (normalize fs u) l)
                rw [hac]
              case inr =>
                right
                -- `defMaskerElem` here is `(opt t).isReq = false`, so the masker is in `es`
                simp only [defMasks, defMaskerElem, hf, FieldDesc.isReq, Bool.false_or] at hdm
                exact hdm
          | splat es' =>
            -- nested splat shape: ruled out by flatness
            exact absurd rfl (hflat.1 es')
    exact ih hflat.2 (fun h => hlive (Or.inl h)) _ _ hdisj

/-- A parameter not live at `l` among the spread elements does not change the field they contribute
    there, under any assignment move confined to it. -/
theorem splatFieldAt_irrel {g g' : Ty_param → FieldDesc} {α : Ty_param} {l : Option Label}
    (hag : ∀ β, β ≠ α → g β = g' β) (es : List SplatElem)
    (hflat : NoNestedSplat es) (hlive : ¬ LiveAt l α es) :
    splatFieldAt g l es = splatFieldAt g' l es := by
  cases es with
  | nil => rfl
  | cons e es' =>
    -- the head seeds the fold; the seed is either assignment-independent or about to be masked
    show splatFoldAt g l es' (elemFieldAt g l e) = splatFoldAt g' l es' (elemFieldAt g' l e)
    have hhead : elemFieldAt g l e = elemFieldAt g' l e ∨ defMasks l es' = true := by
      cases e with
      | spread b =>
        cases b with
        | rigid β =>
          by_cases hβ : β = α
          case pos =>
            -- `e = spread (rigid α)`: not being live forces a definite masker in the tail
            subst hβ
            right
            by_contra hne
            have hfalse : defMasks l es' = false := by
              cases hd : defMasks l es' with
              | false => rfl
              | true  => exact absurd hd hne
            exact hlive (Or.inr ⟨rfl, hfalse⟩)
          case neg => left; show g β = g' β; exact hag β hβ
        | bot => left; rfl
        | top => left; rfl
        | prim p => left; rfl
        | union a b => left; rfl
        | shape row =>
          cases row with
          | simple fs u => left; rfl
          | splat es'' => exact absurd rfl (hflat.1 es'')
    exact splatFoldAt_irrel hag es' hflat.2 (fun h => hlive (Or.inl h)) _ _ hhead

/-- **Liveness irrelevance.**  A parameter not live at `l` in a row does not change the row's field
    there.  The masking refinement of relevance (§28 `rowFieldAt_congr`): there an *unmentioned*
    parameter is irrelevant, here a *masked* one is too. -/
theorem rowFieldAt_liveAt_irrel {g g' : Ty_param → FieldDesc} {α : Ty_param} {l : Option Label}
    (hag : ∀ β, β ≠ α → g β = g' β) (r : Row)
    (hflat : RowNoNested r) (hlive : ¬ RowLiveAt l α r) :
    rowFieldAt g l r = rowFieldAt g' l r := by
  cases r with
  | simple fs u => rfl
  | splat es    => exact splatFieldAt_irrel hag es hflat hlive

/-- Resetting a field's base to its own base is the identity. -/
theorem setBase_self (d : FieldDesc) : d.setBase d.base = d := by cases d <;> rfl

/- ---------------------------------------------------------------------------------------------- -/
/- ## 66. The selected-corner enumeration                                                          -/
/- ---------------------------------------------------------------------------------------------- -/

variable [∀ a b : Base, Decidable (SubBase a b)]

/-- The per-label goal at an assignment: the sub-row's field is a subfield of the super-row's. -/
abbrev goalAt (l : Option Label) (r p : Row) (c : Ty_param → FieldDesc) : Prop :=
  SubField (rowFieldAt c l r) (rowFieldAt c l p)

/-- The coupled enumeration with a per-parameter **corner selector** `sel` in place of the full
    `rigidCorners`.  Identical in shape to `coupledCornerAssigns` (§41) — walk `Ts` front-to-back,
    branch at each `T` over its chosen corners, thread the assignment — but at `T` it branches over
    `sel T (box).1 (box).2` rather than every box corner.  The implementation's `corners_for`
    (`splat.ml`) is one such selector. -/
def coupledCornerAssignsSel (Γ : TyParamEnv) (l : Option Label)
    (sel : Ty_param → FieldDesc → FieldDesc → List FieldDesc) :
    List Ty_param → (Ty_param → FieldDesc) → List (Ty_param → FieldDesc)
  | [],      fa => [fa]
  | T :: Ts, fa =>
      (sel T (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2).flatMap
        (fun d => coupledCornerAssignsSel Γ l sel Ts (Function.update fa T d))

/- ---------------------------------------------------------------------------------------------- -/
/- ## 67. Masking irrelevance (R-relative liveness)                                              -/
/- ---------------------------------------------------------------------------------------------- -/

/-- An element that masks at `l` *relative to a set `R` of parameters known to be `Req`*: a definite
    masker (§64), or a spread of a parameter in `R` (whose field is `Req` under the assignment, so it
    overrides everything to its left under the rightmost-wins fold).  Generalises §64's `defMaskerElem`
    by also counting the `R`-parameters — the always-required rigids the masking analysis identifies. -/
def MaskerElemR (R : Ty_param → Prop) (l : Option Label) (e : SplatElem) : Prop :=
  defMaskerElem l e = true ∨ ∃ u, e = .spread (.rigid u) ∧ R u

/-- A list of elements contains an `R`-masker. -/
def MasksR (R : Ty_param → Prop) (l : Option Label) : List SplatElem → Prop
  | []      => False
  | e :: es => MaskerElemR R l e ∨ MasksR R l es

/-- `α` is **live relative to `R`**: it occurs as a spread `rigid α` with no `R`-masker to its right. -/
def LiveAtR (R : Ty_param → Prop) (l : Option Label) (α : Ty_param) : List SplatElem → Prop
  | []      => False
  | e :: es => LiveAtR R l α es ∨ (e = .spread (.rigid α) ∧ ¬ MasksR R l es)

/-- A row's `R`-relative liveness at `l` (none for a simple row). -/
def RowLiveAtR (R : Ty_param → Prop) (l : Option Label) (α : Ty_param) : Row → Prop
  | .simple _ _ => False
  | .splat es   => LiveAtR R l α es

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- An element that is neither a definite masker nor a spread parameter is not an `R`-masker. -/
theorem not_maskerElemR_of {R : Ty_param → Prop} {l : Option Label} {e : SplatElem}
    (hdm : defMaskerElem l e = false) (hnr : ∀ u, e ≠ .spread (.rigid u)) :
    ¬ MaskerElemR R l e := by
  rintro (h | ⟨u, hu, _⟩)
  · rw [hdm] at h; exact Bool.noConfusion h
  · exact hnr u hu

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- The `R`-relative analogue of `splatFoldAt_irrel` (§65): the fold is unchanged when the assignment
    moves only at `T`, provided `T` is not live relative to `R` and `R`'s parameters are required under
    the assignment (and distinct from `T`).  The `R`-masker case is the only addition over §65 — a
    spread `rigid u` with `u ∈ R` carries a `Req` field (`hRreq`) equal across the two assignments
    (`u ≠ T`), so it overrides both accumulators identically. -/
theorem splatFoldAt_irrelR {c c' : Ty_param → FieldDesc} {T : Ty_param} {l : Option Label}
    (R : Ty_param → Prop) (hag : ∀ β, β ≠ T → c β = c' β)
    (hRreq : ∀ u, R u → (c u).isReq = true) (hRneT : ∀ u, R u → u ≠ T) :
    ∀ (es : List SplatElem), NoNestedSplat es → ¬ LiveAtR R l T es →
      ∀ acc acc' : FieldDesc, (acc = acc' ∨ MasksR R l es) →
        splatFoldAt c l es acc = splatFoldAt c' l es acc' := by
  intro es
  induction es with
  | nil =>
    intro _ _ acc acc' hcc
    rcases hcc with rfl | hms
    case inl => rfl
    case inr => exact hms.elim
  | cons e es ih =>
    intro hflat hlive acc acc' hcc
    show splatFoldAt c l es (mergeField acc (elemFieldAt c l e))
       = splatFoldAt c' l es (mergeField acc' (elemFieldAt c' l e))
    have hdisj : mergeField acc (elemFieldAt c l e) = mergeField acc' (elemFieldAt c' l e)
        ∨ MasksR R l es := by
      cases e with
      | spread b =>
        cases b with
        | rigid β =>
          by_cases hβ : β = T
          case pos =>
            -- `e = spread (rigid T)`: not being `R`-live forces an `R`-masker in the tail
            subst hβ
            right
            by_contra hnm
            exact hlive (Or.inr ⟨rfl, hnm⟩)
          case neg =>
            by_cases hRβ : R β
            case pos =>
              -- `β ∈ R`: its field is `Req` under both assignments and overrides each accumulator
              left
              have hreq : (c β).isReq = true := hRreq β hRβ
              have hcc' : c β = c' β := hag β hβ
              show mergeField acc (c β) = mergeField acc' (c' β)
              rw [← hcc']
              cases hcβ : c β with
              | req b' => rw [mergeField_req, mergeField_req]
              | opt b' => rw [hcβ] at hreq; exact Bool.noConfusion hreq
            case neg =>
              -- `β ∉ R`, `β ≠ T`: not a masker; its field agrees across the two assignments
              have hcc' : c β = c' β := hag β hβ
              rcases hcc with hac | hms
              case inl => left; show mergeField acc (c β) = mergeField acc' (c' β); rw [hac, hcc']
              case inr =>
                right
                rcases hms with hme | hms'
                · exfalso
                  rcases hme with hdm | ⟨u, hu, hRu⟩
                  · exact Bool.noConfusion hdm
                  · simp only [SplatElem.spread.injEq, Base.rigid.injEq] at hu
                    subst hu; exact hRβ hRu
                · exact hms'
        | bot =>
          left
          show mergeField acc (FieldDesc.req .bot) = mergeField acc' (FieldDesc.req .bot)
          rw [mergeField_req, mergeField_req]
        | top =>
          rcases hcc with hac | hms
          case inl => left; show mergeField acc (FieldDesc.opt .bot) = mergeField acc' (FieldDesc.opt .bot); rw [hac]
          case inr =>
            right; rcases hms with hme | hms'
            · exact absurd hme (not_maskerElemR_of rfl (fun u hu => Base.noConfusion (SplatElem.spread.inj hu)))
            · exact hms'
        | prim p =>
          rcases hcc with hac | hms
          case inl => left; show mergeField acc (FieldDesc.opt .bot) = mergeField acc' (FieldDesc.opt .bot); rw [hac]
          case inr =>
            right; rcases hms with hme | hms'
            · exact absurd hme (not_maskerElemR_of rfl (fun u hu => Base.noConfusion (SplatElem.spread.inj hu)))
            · exact hms'
        | union a b =>
          rcases hcc with hac | hms
          case inl => left; show mergeField acc (FieldDesc.opt .bot) = mergeField acc' (FieldDesc.opt .bot); rw [hac]
          case inr =>
            right; rcases hms with hme | hms'
            · exact absurd hme (not_maskerElemR_of rfl (fun u hu => Base.noConfusion (SplatElem.spread.inj hu)))
            · exact hms'
        | shape row =>
          cases row with
          | simple fs u =>
            cases hf : projOpt (normalize fs u) l with
            | req t =>
              left
              show mergeField acc (projOpt (normalize fs u) l) = mergeField acc' (projOpt (normalize fs u) l)
              rw [hf, mergeField_req, mergeField_req]
            | opt t =>
              rcases hcc with hac | hms
              case inl =>
                left
                show mergeField acc (projOpt (normalize fs u) l) = mergeField acc' (projOpt (normalize fs u) l)
                rw [hac]
              case inr =>
                right; rcases hms with hme | hms'
                · refine absurd hme (not_maskerElemR_of ?_ (fun u hu => Base.noConfusion (SplatElem.spread.inj hu)))
                  simp only [defMaskerElem, hf, FieldDesc.isReq]
                · exact hms'
          | splat es' => exact absurd rfl (hflat.1 es')
    exact ih hflat.2 (fun h => hlive (Or.inl h)) _ _ hdisj

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- A parameter not live relative to `R` does not change the field a spread list contributes. -/
theorem splatFieldAt_irrelR {c c' : Ty_param → FieldDesc} {T : Ty_param} {l : Option Label}
    (R : Ty_param → Prop) (hag : ∀ β, β ≠ T → c β = c' β)
    (hRreq : ∀ u, R u → (c u).isReq = true) (hRneT : ∀ u, R u → u ≠ T)
    (es : List SplatElem) (hflat : NoNestedSplat es) (hlive : ¬ LiveAtR R l T es) :
    splatFieldAt c l es = splatFieldAt c' l es := by
  cases es with
  | nil => rfl
  | cons e es' =>
    show splatFoldAt c l es' (elemFieldAt c l e) = splatFoldAt c' l es' (elemFieldAt c' l e)
    have hhead : elemFieldAt c l e = elemFieldAt c' l e ∨ MasksR R l es' := by
      cases e with
      | spread b =>
        cases b with
        | rigid β =>
          by_cases hβ : β = T
          case pos => subst hβ; right; by_contra hnm; exact hlive (Or.inr ⟨rfl, hnm⟩)
          case neg => left; show c β = c' β; exact hag β hβ
        | bot => left; rfl
        | top => left; rfl
        | prim p => left; rfl
        | union a b => left; rfl
        | shape row =>
          cases row with
          | simple fs u => left; rfl
          | splat es'' => exact absurd rfl (hflat.1 es'')
    exact splatFoldAt_irrelR R hag hRreq hRneT es' hflat.2 (fun h => hlive (Or.inl h)) _ _ hhead

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- **Masking irrelevance.**  A parameter not live relative to `R` in a row does not change the row's
    field there.  When `R` is the set of always-required parameters, this is the masking shortcut's
    independence fact: a parameter overwritten by an always-required field to its right cannot affect
    the projection. -/
theorem rowFieldAt_liveAtR_irrel {c c' : Ty_param → FieldDesc} {T : Ty_param} {l : Option Label}
    (R : Ty_param → Prop) (hag : ∀ β, β ≠ T → c β = c' β)
    (hRreq : ∀ u, R u → (c u).isReq = true) (hRneT : ∀ u, R u → u ≠ T)
    (r : Row) (hflat : RowNoNested r) (hlive : ¬ RowLiveAtR R l T r) :
    rowFieldAt c l r = rowFieldAt c' l r := by
  cases r with
  | simple fs u => rfl
  | splat es    => exact splatFieldAt_irrelR R hag hRreq hRneT es hflat hlive

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- A subfield of a required field is required. -/
theorem subField_isReq {x y : FieldDesc} (h : SubField x y) (hy : y.isReq = true) :
    x.isReq = true := by
  cases h with
  | req_req _ => rfl
  | req_opt _ => rfl
  | opt_opt _ => exact Bool.noConfusion hy

/-- **Always-required parameters take required corners.**  If a parameter's upper bound projects to a
    required field at `l` under *every* assignment, then every corner the enumeration assigns it is
    required — its box upper is required, and a corner lies below it.  This is what lets the masking
    shortcut treat such a parameter as a definite masker of everything to its left. -/
theorem coupledCornerAssigns_isReq (Γ : TyParamEnv) (l : Option Label) (u : Ty_param)
    (hu : ∀ g, (fieldBoundsAt Γ g l u).2.isReq = true) :
    ∀ (Ts : List Ty_param), Ts.Nodup → u ∈ Ts → ∀ (fa : Ty_param → FieldDesc),
      ∀ c ∈ coupledCornerAssigns Γ l Ts fa, (c u).isReq = true := by
  intro Ts
  induction Ts with
  | nil => intro _ huin; exact absurd huin (by simp)
  | cons U rest ih =>
    intro hnodup huin fa c hc
    have hUnotin : U ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup' : rest.Nodup := (List.nodup_cons.mp hnodup).2
    rw [coupledCornerAssigns, List.mem_flatMap] at hc
    obtain ⟨d, hd, hcd⟩ := hc
    rcases List.mem_cons.mp huin with rfl | hurest
    · -- `u = U`: its corner `d` lies in the box whose upper is required, so `d` is required
      have hcu : c u = d := by
        rw [coupledCornerAssigns_off Γ l rest _ c hcd u hUnotin, Function.update_self]
      rw [hcu]
      exact subField_isReq (mem_rigidCorners hd).2 (hu fa)
    · -- `u` lies in the tail: the induction hypothesis
      exact ih hnodup' hurest (Function.update fa U d) c hcd

/- ---------------------------------------------------------------------------------------------- -/
/- ## 68. The selector adequacy condition                                                        -/
/- ---------------------------------------------------------------------------------------------- -/

/-- A parameter is **always required** at `l`: its upper-bound row projects to a required field there
    under every assignment.  Such a parameter takes only required corners (`coupledCornerAssigns_isReq`,
    §70), so it acts as a definite masker of everything to its left — the masking analysis's
    always-required rightward rigid, restricted to the case where the requiredness is forced by the
    bound itself (independent of the assignment). -/
def AlwaysReqAt (Γ : TyParamEnv) (l : Option Label) (u : Ty_param) : Prop :=
  ∀ g, (fieldBoundsAt Γ g l u).2.isReq = true

/-- A selector is **adequate** at `T` when its choice for `T` is one the full check can be cut down to
    without changing the answer.  The disjuncts mirror `corners_for`'s branches: keep the full
    `rigidCorners`; or keep only the upper endpoint `[hi]` when the super side is independent of `T` —
    either because `T` is not live there (free-single-side) or because `T` is masked there by an
    always-required parameter to its right (masking); or only the lower endpoint `[lo]`, the mirrors for
    the sub side.  Each cut needs `T` *free* (no parameter in `Ts` depends on it, so its corner does not
    move another box).  The masking masker set keys on `rowMentions`, so it is independent of the
    enumeration list. -/
def SelAdequate (Γ : TyParamEnv) (l : Option Label) (r p : Row)
    (sel : Ty_param → FieldDesc → FieldDesc → List FieldDesc)
    (Ts : List Ty_param) (T : Ty_param) : Prop :=
  (∀ lo hi, sel T lo hi = rigidCorners lo hi)
  ∨ ((∀ lo hi, sel T lo hi = [hi]) ∧ (∀ U ∈ Ts, ¬ DependsOn Γ U T)
      ∧ ¬ RowLiveAt l T p ∧ RowNoNested p)
  ∨ ((∀ lo hi, sel T lo hi = [lo]) ∧ (∀ U ∈ Ts, ¬ DependsOn Γ U T)
      ∧ ¬ RowLiveAt l T r ∧ RowNoNested r)
  ∨ ((∀ lo hi, sel T lo hi = [hi]) ∧ (∀ U ∈ Ts, ¬ DependsOn Γ U T)
      ∧ ¬ RowLiveAtR (fun u => rowMentions p u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) l T p ∧ RowNoNested p)
  ∨ ((∀ lo hi, sel T lo hi = [lo]) ∧ (∀ U ∈ Ts, ¬ DependsOn Γ U T)
      ∧ ¬ RowLiveAtR (fun u => rowMentions r u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) l T r ∧ RowNoNested r)

/- ---------------------------------------------------------------------------------------------- -/
/- ## 69. The selected check decides exactly what the full check does                            -/
/- ---------------------------------------------------------------------------------------------- -/

/-- **Cross-seed corner correspondence for a free parameter.**  When `T` is free for `Ts` (no `Ts`
    parameter depends on it) and outside `Ts`, every corner `c` of the enumeration seeded at
    `update fa T d` has a corner `c₀` of the enumeration seeded at `update fa T e` that agrees with it
    *everywhere except `T`* — `c T = d`, `c₀ T = e`.  Because no `Ts` box reads `T`, the corner choices
    coincide (`coupledCornerAssigns_match`), and both carry their seed off `Ts` (`coupledCornerAssigns_off`). -/
theorem match_off_T (Γ : TyParamEnv) (l : Option Label) (Ts : List Ty_param)
    (hnodup : Ts.Nodup) (htopo : TopoSorted Γ Ts) (T : Ty_param) (hTnotin : T ∉ Ts)
    (hfree : ∀ U ∈ Ts, ¬ DependsOn Γ U T) (fa : Ty_param → FieldDesc) (d e : FieldDesc)
    {c : Ty_param → FieldDesc} (hc : c ∈ coupledCornerAssigns Γ l Ts (Function.update fa T d)) :
    ∃ c₀, c₀ ∈ coupledCornerAssigns Γ l Ts (Function.update fa T e)
      ∧ (∀ β, β ≠ T → c β = c₀ β) ∧ c T = d ∧ c₀ T = e := by
  -- the corner choices coincide because no `Ts` box reads `T`, where the two seeds differ
  obtain ⟨c₀, hc₀mem, hc₀eq⟩ := coupledCornerAssigns_match Γ l Ts hnodup htopo
    (Function.update fa T d) (Function.update fa T e)
    (fun α ⟨U, hU, hdep⟩ _ => by
      by_cases hαT : α = T
      case pos => exact absurd (hαT ▸ hdep) (hfree U hU)
      case neg => rw [Function.update_of_ne hαT, Function.update_of_ne hαT])
    c hc
  refine ⟨c₀, hc₀mem, ?_, ?_, ?_⟩
  · -- agreement off `T`: inside `Ts` by the match, outside by both carrying the (off-`T`-equal) seeds
    intro β hβ
    by_cases hβin : β ∈ Ts
    case pos => exact hc₀eq β hβin
    case neg =>
      rw [coupledCornerAssigns_off Γ l Ts _ c hc β hβin,
          coupledCornerAssigns_off Γ l Ts _ c₀ hc₀mem β hβin,
          Function.update_of_ne hβ, Function.update_of_ne hβ]
  · rw [coupledCornerAssigns_off Γ l Ts _ c hc T hTnotin, Function.update_self]
  · rw [coupledCornerAssigns_off Γ l Ts _ c₀ hc₀mem T hTnotin, Function.update_self]

/-- **The selected check is faithful.**  For an adequate selector over `TopoSorted` `Ts` with
    consistent boxes, the per-label goal holds at every selected-enumeration corner iff it holds at
    every full-enumeration corner.  The cut corners are redundant: a parameter whose side is
    independent of it (not live there, or masked there by an always-required parameter to its right)
    fixes the worst case at one endpoint — monotonicity (`rowFieldAt_mono`) on the side it affects,
    irrelevance (`rowFieldAt_liveAt_irrel` for non-liveness, `rowFieldAt_liveAtR_irrel` for masking) on
    the side it does not — and being free its corner does not perturb the rest of the enumeration
    (`match_off_T`).  The seed-required invariant `hseedReq` carries the fact that an already-assigned
    always-required masker holds a required value, so masking stays valid as the list is peeled. -/
theorem goalcheck_sel_iff (Γ : TyParamEnv) (l : Option Label) (r p : Row)
    (sel : Ty_param → FieldDesc → FieldDesc → List FieldDesc)
    (hboxcons : ∀ (fa : Ty_param → FieldDesc) (T : Ty_param),
      SubField (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2) :
    ∀ (Ts : List Ty_param), Ts.Nodup → TopoSorted Γ Ts →
      (∀ T ∈ Ts, SelAdequate Γ l r p sel Ts T) →
      ∀ (fa : Ty_param → FieldDesc),
        (∀ u, (rowMentions r u ∨ rowMentions p u) → AlwaysReqAt Γ l u → u ∉ Ts →
          (fa u).isReq = true) →
        ((∀ c ∈ coupledCornerAssignsSel Γ l sel Ts fa, goalAt l r p c) ↔
         (∀ c ∈ coupledCornerAssigns Γ l Ts fa, goalAt l r p c)) := by
  intro Ts
  induction Ts with
  | nil =>
    -- both enumerations are the singleton `[fa]`
    intro _ _ _ fa _; exact Iff.rfl
  | cons T Ts' IH =>
    intro hnodup htopo hadeq fa hseedReq
    have hTnotin : T ∉ Ts' := (List.nodup_cons.mp hnodup).1
    have hnodup' : Ts'.Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨htopoHd, htopoTl⟩ :
        (∀ α, DependsOn Γ T α → α ∉ T :: Ts') ∧ TopoSorted Γ Ts' := htopo
    -- adequacy weakens to the tail (only the free condition shrinks; masker sets key on `rowMentions`)
    have hadeq' : ∀ T'' ∈ Ts', SelAdequate Γ l r p sel Ts' T'' := by
      intro T'' hT''
      rcases hadeq T'' (List.mem_cons_of_mem T hT'') with
        hfb | ⟨hso, hfree, hrest⟩ | ⟨hso, hfree, hrest⟩ | ⟨hso, hfree, hrest⟩ | ⟨hso, hfree, hrest⟩
      · exact Or.inl hfb
      · exact Or.inr (Or.inl ⟨hso, fun U hU => hfree U (List.mem_cons_of_mem T hU), hrest⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hso, fun U hU => hfree U (List.mem_cons_of_mem T hU), hrest⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hso, fun U hU => hfree U (List.mem_cons_of_mem T hU), hrest⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hso, fun U hU => hfree U (List.mem_cons_of_mem T hU), hrest⟩)))
    -- the head box and its endpoints, which are corners by consistency
    have hboxconsT : SubField (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2 := hboxcons fa T
    have hlo_mem : (fieldBoundsAt Γ fa l T).1 ∈
        rigidCorners (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2 := by
      have h := mem_rigidCorners_lo (subField_refl (fieldBoundsAt Γ fa l T).1) hboxconsT
      rwa [setBase_self] at h
    have hhi_mem : (fieldBoundsAt Γ fa l T).2 ∈
        rigidCorners (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2 := by
      have h := mem_rigidCorners_hi hboxconsT (subField_refl (fieldBoundsAt Γ fa l T).2)
      rwa [setBase_self] at h
    -- the seed-required invariant is maintained when a box corner `d` is added at `T`
    have hseed_step : ∀ d, d ∈ rigidCorners (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2 →
        ∀ u, (rowMentions r u ∨ rowMentions p u) → AlwaysReqAt Γ l u → u ∉ Ts' →
          (Function.update fa T d u).isReq = true := by
      intro d hd u hmen hAR huts'
      by_cases huT : u = T
      · subst huT; rw [Function.update_self]; exact subField_isReq (mem_rigidCorners hd).2 (hAR fa)
      · rw [Function.update_of_ne huT]
        exact hseedReq u hmen hAR (by rw [List.mem_cons, not_or]; exact ⟨huT, huts'⟩)
    rcases hadeq T List.mem_cons_self with
      hfb | ⟨hso, hfree, hlivep, hflatp⟩ | ⟨hso, hfree, hliver, hflatr⟩
        | ⟨hso, hfree, hmaskp, hflatp⟩ | ⟨hso, hfree, hmaskr, hflatr⟩
    case inl =>
      -- fallback: `sel` keeps the full corners here, so the enumerations agree branch-by-branch
      have hsel : sel T (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2
          = rigidCorners (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2 := hfb _ _
      constructor
      · intro Hsel c hc
        rw [coupledCornerAssigns, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        have hSeld : ∀ c' ∈ coupledCornerAssignsSel Γ l sel Ts' (Function.update fa T d),
            goalAt l r p c' := fun c' hc' => Hsel c' (by
          rw [coupledCornerAssignsSel, List.mem_flatMap]; exact ⟨d, by rw [hsel]; exact hd, hc'⟩)
        exact (IH hnodup' htopoTl hadeq' (Function.update fa T d) (hseed_step d hd)).mp hSeld c hcd
      · intro Hfull c hc
        rw [coupledCornerAssignsSel, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        rw [hsel] at hd
        have hFulld : ∀ c' ∈ coupledCornerAssigns Γ l Ts' (Function.update fa T d),
            goalAt l r p c' := fun c' hc' => Hfull c' (by
          rw [coupledCornerAssigns, List.mem_flatMap]; exact ⟨d, hd, hc'⟩)
        exact (IH hnodup' htopoTl hadeq' (Function.update fa T d) (hseed_step d hd)).mpr hFulld c hcd
    case inr.inl =>
      -- free-single-side, sub only: `sel T = [hi]`; super side independent (not live), sub monotone
      have hfree' : ∀ U ∈ Ts', ¬ DependsOn Γ U T := fun U hU => hfree U (List.mem_cons_of_mem T hU)
      have hso' : sel T (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2
          = [(fieldBoundsAt Γ fa l T).2] := hso _ _
      constructor
      · intro Hsel c hc
        rw [coupledCornerAssigns, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        have hSel_hi : ∀ c' ∈ coupledCornerAssignsSel Γ l sel Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).2), goalAt l r p c' := fun c' hc' => Hsel c' (by
          rw [coupledCornerAssignsSel, List.mem_flatMap]
          exact ⟨(fieldBoundsAt Γ fa l T).2, by rw [hso']; exact List.mem_singleton.mpr rfl, hc'⟩)
        have Hfull_hi := (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).2)
          (hseed_step _ hhi_mem)).mp hSel_hi
        obtain ⟨c₀, hc₀mem, hag, hcT, hc₀T⟩ :=
          match_off_T Γ l Ts' hnodup' htopoTl T hTnotin hfree' fa d (fieldBoundsAt Γ fa l T).2 hcd
        have hGc₀ : goalAt l r p c₀ := Hfull_hi c₀ hc₀mem
        have hmono : ∀ β, SubField (c β) (c₀ β) := by
          intro β; by_cases hβ : β = T
          case pos => subst hβ; rw [hcT, hc₀T]; exact (mem_rigidCorners hd).2
          case neg => rw [hag β hβ]; exact subField_refl _
        have hr : SubField (rowFieldAt c l r) (rowFieldAt c₀ l r) := rowFieldAt_mono hmono l r
        have hpeq : rowFieldAt c l p = rowFieldAt c₀ l p := rowFieldAt_liveAt_irrel hag p hflatp hlivep
        show SubField (rowFieldAt c l r) (rowFieldAt c l p)
        rw [hpeq]; exact subField_trans hr hGc₀
      · intro Hfull c hc
        rw [coupledCornerAssignsSel, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        rw [hso', List.mem_singleton] at hd; subst hd
        have hFull_hi : ∀ c' ∈ coupledCornerAssigns Γ l Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).2), goalAt l r p c' := fun c' hc' => Hfull c' (by
          rw [coupledCornerAssigns, List.mem_flatMap]; exact ⟨(fieldBoundsAt Γ fa l T).2, hhi_mem, hc'⟩)
        exact (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).2)
          (hseed_step _ hhi_mem)).mpr hFull_hi c hcd
    case inr.inr.inl =>
      -- free-single-side, super only: `sel T = [lo]`; sub side independent (not live), super monotone
      have hfree' : ∀ U ∈ Ts', ¬ DependsOn Γ U T := fun U hU => hfree U (List.mem_cons_of_mem T hU)
      have hso' : sel T (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2
          = [(fieldBoundsAt Γ fa l T).1] := hso _ _
      constructor
      · intro Hsel c hc
        rw [coupledCornerAssigns, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        have hSel_lo : ∀ c' ∈ coupledCornerAssignsSel Γ l sel Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).1), goalAt l r p c' := fun c' hc' => Hsel c' (by
          rw [coupledCornerAssignsSel, List.mem_flatMap]
          exact ⟨(fieldBoundsAt Γ fa l T).1, by rw [hso']; exact List.mem_singleton.mpr rfl, hc'⟩)
        have Hfull_lo := (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).1)
          (hseed_step _ hlo_mem)).mp hSel_lo
        obtain ⟨c₀, hc₀mem, hag, hcT, hc₀T⟩ :=
          match_off_T Γ l Ts' hnodup' htopoTl T hTnotin hfree' fa d (fieldBoundsAt Γ fa l T).1 hcd
        have hGc₀ : goalAt l r p c₀ := Hfull_lo c₀ hc₀mem
        have hmono : ∀ β, SubField (c₀ β) (c β) := by
          intro β; by_cases hβ : β = T
          case pos => subst hβ; rw [hcT, hc₀T]; exact (mem_rigidCorners hd).1
          case neg => rw [hag β hβ]; exact subField_refl _
        have hp : SubField (rowFieldAt c₀ l p) (rowFieldAt c l p) := rowFieldAt_mono hmono l p
        have hreq : rowFieldAt c l r = rowFieldAt c₀ l r := rowFieldAt_liveAt_irrel hag r hflatr hliver
        show SubField (rowFieldAt c l r) (rowFieldAt c l p)
        rw [hreq]; exact subField_trans hGc₀ hp
      · intro Hfull c hc
        rw [coupledCornerAssignsSel, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        rw [hso', List.mem_singleton] at hd; subst hd
        have hFull_lo : ∀ c' ∈ coupledCornerAssigns Γ l Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).1), goalAt l r p c' := fun c' hc' => Hfull c' (by
          rw [coupledCornerAssigns, List.mem_flatMap]; exact ⟨(fieldBoundsAt Γ fa l T).1, hlo_mem, hc'⟩)
        exact (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).1)
          (hseed_step _ hlo_mem)).mpr hFull_lo c hcd
    case inr.inr.inr.inl =>
      -- masking, super masked: `sel T = [hi]`; super side independent (masked), sub monotone
      have hfree' : ∀ U ∈ Ts', ¬ DependsOn Γ U T := fun U hU => hfree U (List.mem_cons_of_mem T hU)
      have hso' : sel T (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2
          = [(fieldBoundsAt Γ fa l T).2] := hso _ _
      constructor
      · intro Hsel c hc
        rw [coupledCornerAssigns, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        have hSel_hi : ∀ c' ∈ coupledCornerAssignsSel Γ l sel Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).2), goalAt l r p c' := fun c' hc' => Hsel c' (by
          rw [coupledCornerAssignsSel, List.mem_flatMap]
          exact ⟨(fieldBoundsAt Γ fa l T).2, by rw [hso']; exact List.mem_singleton.mpr rfl, hc'⟩)
        have Hfull_hi := (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).2)
          (hseed_step _ hhi_mem)).mp hSel_hi
        obtain ⟨c₀, hc₀mem, hag, hcT, hc₀T⟩ :=
          match_off_T Γ l Ts' hnodup' htopoTl T hTnotin hfree' fa d (fieldBoundsAt Γ fa l T).2 hcd
        have hGc₀ : goalAt l r p c₀ := Hfull_hi c₀ hc₀mem
        have hmono : ∀ β, SubField (c β) (c₀ β) := by
          intro β; by_cases hβ : β = T
          case pos => subst hβ; rw [hcT, hc₀T]; exact (mem_rigidCorners hd).2
          case neg => rw [hag β hβ]; exact subField_refl _
        have hr : SubField (rowFieldAt c l r) (rowFieldAt c₀ l r) := rowFieldAt_mono hmono l r
        -- the always-required maskers hold required values: in the tail by `coupledCornerAssigns_isReq`,
        -- in the seed by `hseedReq`
        have hRreq : ∀ u, (rowMentions p u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) → (c u).isReq = true := by
          rintro u ⟨hmen, huT, hAR⟩
          by_cases huTs : u ∈ Ts'
          · exact coupledCornerAssigns_isReq Γ l u hAR Ts' hnodup' huTs (Function.update fa T d) c hcd
          · rw [coupledCornerAssigns_off Γ l Ts' _ c hcd u huTs, Function.update_of_ne huT]
            exact hseedReq u (Or.inr hmen) hAR (by rw [List.mem_cons, not_or]; exact ⟨huT, huTs⟩)
        have hpeq : rowFieldAt c l p = rowFieldAt c₀ l p :=
          rowFieldAt_liveAtR_irrel (fun u => rowMentions p u ∧ u ≠ T ∧ AlwaysReqAt Γ l u)
            hag hRreq (fun u hu => hu.2.1) p hflatp hmaskp
        show SubField (rowFieldAt c l r) (rowFieldAt c l p)
        rw [hpeq]; exact subField_trans hr hGc₀
      · intro Hfull c hc
        rw [coupledCornerAssignsSel, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        rw [hso', List.mem_singleton] at hd; subst hd
        have hFull_hi : ∀ c' ∈ coupledCornerAssigns Γ l Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).2), goalAt l r p c' := fun c' hc' => Hfull c' (by
          rw [coupledCornerAssigns, List.mem_flatMap]; exact ⟨(fieldBoundsAt Γ fa l T).2, hhi_mem, hc'⟩)
        exact (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).2)
          (hseed_step _ hhi_mem)).mpr hFull_hi c hcd
    case inr.inr.inr.inr =>
      -- masking, sub masked: `sel T = [lo]`; sub side independent (masked), super monotone
      have hfree' : ∀ U ∈ Ts', ¬ DependsOn Γ U T := fun U hU => hfree U (List.mem_cons_of_mem T hU)
      have hso' : sel T (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2
          = [(fieldBoundsAt Γ fa l T).1] := hso _ _
      constructor
      · intro Hsel c hc
        rw [coupledCornerAssigns, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        have hSel_lo : ∀ c' ∈ coupledCornerAssignsSel Γ l sel Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).1), goalAt l r p c' := fun c' hc' => Hsel c' (by
          rw [coupledCornerAssignsSel, List.mem_flatMap]
          exact ⟨(fieldBoundsAt Γ fa l T).1, by rw [hso']; exact List.mem_singleton.mpr rfl, hc'⟩)
        have Hfull_lo := (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).1)
          (hseed_step _ hlo_mem)).mp hSel_lo
        obtain ⟨c₀, hc₀mem, hag, hcT, hc₀T⟩ :=
          match_off_T Γ l Ts' hnodup' htopoTl T hTnotin hfree' fa d (fieldBoundsAt Γ fa l T).1 hcd
        have hGc₀ : goalAt l r p c₀ := Hfull_lo c₀ hc₀mem
        have hmono : ∀ β, SubField (c₀ β) (c β) := by
          intro β; by_cases hβ : β = T
          case pos => subst hβ; rw [hcT, hc₀T]; exact (mem_rigidCorners hd).1
          case neg => rw [hag β hβ]; exact subField_refl _
        have hp : SubField (rowFieldAt c₀ l p) (rowFieldAt c l p) := rowFieldAt_mono hmono l p
        have hRreq : ∀ u, (rowMentions r u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) → (c u).isReq = true := by
          rintro u ⟨hmen, huT, hAR⟩
          by_cases huTs : u ∈ Ts'
          · exact coupledCornerAssigns_isReq Γ l u hAR Ts' hnodup' huTs (Function.update fa T d) c hcd
          · rw [coupledCornerAssigns_off Γ l Ts' _ c hcd u huTs, Function.update_of_ne huT]
            exact hseedReq u (Or.inl hmen) hAR (by rw [List.mem_cons, not_or]; exact ⟨huT, huTs⟩)
        have hreq : rowFieldAt c l r = rowFieldAt c₀ l r :=
          rowFieldAt_liveAtR_irrel (fun u => rowMentions r u ∧ u ≠ T ∧ AlwaysReqAt Γ l u)
            hag hRreq (fun u hu => hu.2.1) r hflatr hmaskr
        show SubField (rowFieldAt c l r) (rowFieldAt c l p)
        rw [hreq]; exact subField_trans hGc₀ hp
      · intro Hfull c hc
        rw [coupledCornerAssignsSel, List.mem_flatMap] at hc
        obtain ⟨d, hd, hcd⟩ := hc
        rw [hso', List.mem_singleton] at hd; subst hd
        have hFull_lo : ∀ c' ∈ coupledCornerAssigns Γ l Ts'
            (Function.update fa T (fieldBoundsAt Γ fa l T).1), goalAt l r p c' := fun c' hc' => Hfull c' (by
          rw [coupledCornerAssigns, List.mem_flatMap]; exact ⟨(fieldBoundsAt Γ fa l T).1, hlo_mem, hc'⟩)
        exact (IH hnodup' htopoTl hadeq' (Function.update fa T (fieldBoundsAt Γ fa l T).1)
          (hseed_step _ hlo_mem)).mpr hFull_lo c hcd


/- ---------------------------------------------------------------------------------------------- -/
/- ## 70. The coupled characterization against the selected enumeration                          -/
/- ---------------------------------------------------------------------------------------------- -/

/-- **Coupled characterization, selected enumeration.**  The §63 characterization with the cheaper
    selected enumeration in place of the full one: for a *per-label* adequate selector `selAt` with
    consistent boxes, `SemSubRow` is equivalent to the per-label goal holding at every *selected*
    corner.  Obtained by composing the full-enumeration characterization
    (`semSubRow_iff_coupledCorners`) with the selected-vs-full equivalence (`goalcheck_sel_iff`) at
    each checked label.  The selector is indexed by the label because the implementation recomputes its
    live sets per label (`live_spread_at sub label`). -/
theorem semSubRow_iff_coupledCornersSel (r p : Row) (Γ : TyParamEnv) (Ts : List Ty_param)
    (selAt : Option Label → Ty_param → FieldDesc → FieldDesc → List FieldDesc)
    (dflt : Ty_param → FieldDesc) (lf : Label)
    (hnodup : Ts.Nodup) (htopo : TopoSorted Γ Ts) (hclosed : BoundClosed Γ Ts)
    (hr : GroundRow r) (hp : GroundRow p)
    (hdecl : ∀ U ∈ Ts, ∃ bs, Γ U = some bs) (hTs_all : ∀ α b, Γ α = some b → α ∈ Ts)
    (hground : ∀ T b, Γ T = some b → GroundRow (rowOfBase b.lower) ∧ GroundRow (rowOfBase b.upper))
    (hcons : ∀ (l : Option Label) (U : Ty_param) (acc' : Ty_param → FieldDesc),
      SubBase (fieldBoundsAt Γ acc' l U).1.base (fieldBoundsAt Γ acc' l U).2.base)
    (hconsist : ∀ T b, Γ T = some b → ∀ ρ,
      SubField_row (evalRow ρ (rowOfBase b.lower)) (evalRow ρ (rowOfBase b.upper)))
    (hdflt : ∀ α, RigidFreeField (dflt α))
    (hrelr : ∀ α, rowMentions r α → α ∈ Ts) (hrelp : ∀ α, rowMentions p α → α ∈ Ts)
    (hlf : lf ∉ rowLabels r ++ rowLabels p ++ coupledBoundLabels Γ Ts)
    (hboxcons : ∀ (l : Option Label) (fa : Ty_param → FieldDesc) (T : Ty_param),
      SubField (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2)
    (hadeq : ∀ l₀ ∈ rowLabels r ++ rowLabels p ++ coupledBoundLabels Γ Ts ++ [lf],
      ∀ T ∈ Ts, SelAdequate Γ (some l₀) r p (selAt (some l₀)) Ts T) :
    SemSubRow r p Γ ↔
      ∀ l₀ ∈ rowLabels r ++ rowLabels p ++ coupledBoundLabels Γ Ts ++ [lf],
        ∀ c ∈ coupledCornerAssignsSel Γ (some l₀) (selAt (some l₀)) Ts dflt,
          SubField (rowFieldAt c (some l₀) r) (rowFieldAt c (some l₀) p) := by
  -- full-enumeration characterization, then swap the full check for the selected one at each label
  refine (semSubRow_iff_coupledCorners r p Γ Ts dflt lf hnodup htopo hclosed hr hp hdecl hTs_all
    hground hcons hconsist hdflt hrelr hrelp hlf).trans ?_
  refine forall_congr' (fun l₀ => imp_congr_right (fun hl₀ => ?_))
  -- the seed-required invariant is vacuous at the full list: every mentioned parameter is in `Ts`
  exact (goalcheck_sel_iff Γ (some l₀) r p (selAt (some l₀)) (hboxcons (some l₀)) Ts hnodup htopo
    (hadeq l₀ hl₀) dflt
    (fun u hmen _ huts => absurd (Or.elim hmen (hrelr u) (hrelp u)) huts)).symm

/- ---------------------------------------------------------------------------------------------- -/
/- ## 71. The `corners_for` selector                                                             -/
/- ---------------------------------------------------------------------------------------------- -/

open Classical in
/-- The implementation's `corners_for` (`splat.ml`), free-single-side and masking cuts.  A *free*
    parameter (no parameter in `Ts` depends on it) live in only the sub-row keeps just its upper
    endpoint; live in only the super-row keeps just its lower endpoint; masked on the super-row (by an
    always-required parameter to its right) keeps the upper endpoint; masked on the sub-row keeps the
    lower endpoint; everything else keeps the full corners.  The first two are `corners_for`'s
    `is_free && in_sub && ¬in_super → [upper]` / `is_free && ¬in_sub && in_super → [lower]`; the next
    two are its both-sides masking branch (`masking_super = Masked → [upper]`,
    `masking_sub = Masked → [lower]`), restricted to *definite* always-required maskers (`AlwaysReqAt`).
    Noncomputable because the classification branches on the propositional liveness/dependency facts
    directly (as does the surrounding `decidableSemSubRow_coupled`). -/
noncomputable def cornersFor (Γ : TyParamEnv) (r p : Row) (Ts : List Ty_param)
    (l : Option Label) (T : Ty_param) (lo hi : FieldDesc) : List FieldDesc :=
  if (∀ U ∈ Ts, ¬ DependsOn Γ U T) ∧ RowLiveAt l T r ∧ ¬ RowLiveAt l T p then [hi]
  else if (∀ U ∈ Ts, ¬ DependsOn Γ U T) ∧ ¬ RowLiveAt l T r ∧ RowLiveAt l T p then [lo]
  else if (∀ U ∈ Ts, ¬ DependsOn Γ U T)
      ∧ ¬ RowLiveAtR (fun u => rowMentions p u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) l T p then [hi]
  else if (∀ U ∈ Ts, ¬ DependsOn Γ U T)
      ∧ ¬ RowLiveAtR (fun u => rowMentions r u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) l T r then [lo]
  else rigidCorners lo hi

/-- `cornersFor` is an adequate selector at every parameter (for flat rows): each of its five branches
    is one of `SelAdequate`'s disjuncts, with the branch condition supplying exactly the freeness and
    the one-sided independence (non-liveness or masking) that disjunct requires. -/
theorem cornersFor_adequate (Γ : TyParamEnv) (r p : Row) (Ts : List Ty_param) (l : Option Label)
    (hflatr : RowNoNested r) (hflatp : RowNoNested p) (T : Ty_param) :
    SelAdequate Γ l r p (cornersFor Γ r p Ts l) Ts T := by
  by_cases h1 : (∀ U ∈ Ts, ¬ DependsOn Γ U T) ∧ RowLiveAt l T r ∧ ¬ RowLiveAt l T p
  case pos =>
    -- free, live in sub only ⇒ upper endpoint
    exact Or.inr (Or.inl ⟨fun lo hi => by unfold cornersFor; rw [if_pos h1], h1.1, h1.2.2, hflatp⟩)
  case neg =>
    by_cases h2 : (∀ U ∈ Ts, ¬ DependsOn Γ U T) ∧ ¬ RowLiveAt l T r ∧ RowLiveAt l T p
    case pos =>
      -- free, live in super only ⇒ lower endpoint
      exact Or.inr (Or.inr (Or.inl
        ⟨fun lo hi => by unfold cornersFor; rw [if_neg h1, if_pos h2], h2.1, h2.2.1, hflatr⟩))
    case neg =>
      by_cases h3 : (∀ U ∈ Ts, ¬ DependsOn Γ U T)
          ∧ ¬ RowLiveAtR (fun u => rowMentions p u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) l T p
      case pos =>
        -- free, masked on super ⇒ upper endpoint
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨fun lo hi => by unfold cornersFor; rw [if_neg h1, if_neg h2, if_pos h3], h3.1, h3.2, hflatp⟩)))
      case neg =>
        by_cases h4 : (∀ U ∈ Ts, ¬ DependsOn Γ U T)
            ∧ ¬ RowLiveAtR (fun u => rowMentions r u ∧ u ≠ T ∧ AlwaysReqAt Γ l u) l T r
        case pos =>
          -- free, masked on sub ⇒ lower endpoint
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨fun lo hi => by unfold cornersFor; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4],
              h4.1, h4.2, hflatr⟩)))
        case neg =>
          -- otherwise the full corners
          exact Or.inl (fun lo hi => by unfold cornersFor; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4])

/-- **The `corners_for` check decides `SemSubRow`.**  Specialises `semSubRow_iff_coupledCornersSel`
    to the `cornersFor` selector, discharging adequacy by `cornersFor_adequate` (needing only that the
    rows are flat).  So the implementation's free-single-side and (definite) masking corner cuts are
    faithful: the enumeration they produce decides `SemSubRow` exactly as the full enumeration does. -/
theorem semSubRow_iff_cornersFor (r p : Row) (Γ : TyParamEnv) (Ts : List Ty_param)
    (dflt : Ty_param → FieldDesc) (lf : Label)
    (hnodup : Ts.Nodup) (htopo : TopoSorted Γ Ts) (hclosed : BoundClosed Γ Ts)
    (hr : GroundRow r) (hp : GroundRow p)
    (hdecl : ∀ U ∈ Ts, ∃ bs, Γ U = some bs) (hTs_all : ∀ α b, Γ α = some b → α ∈ Ts)
    (hground : ∀ T b, Γ T = some b → GroundRow (rowOfBase b.lower) ∧ GroundRow (rowOfBase b.upper))
    (hcons : ∀ (l : Option Label) (U : Ty_param) (acc' : Ty_param → FieldDesc),
      SubBase (fieldBoundsAt Γ acc' l U).1.base (fieldBoundsAt Γ acc' l U).2.base)
    (hconsist : ∀ T b, Γ T = some b → ∀ ρ,
      SubField_row (evalRow ρ (rowOfBase b.lower)) (evalRow ρ (rowOfBase b.upper)))
    (hdflt : ∀ α, RigidFreeField (dflt α))
    (hrelr : ∀ α, rowMentions r α → α ∈ Ts) (hrelp : ∀ α, rowMentions p α → α ∈ Ts)
    (hlf : lf ∉ rowLabels r ++ rowLabels p ++ coupledBoundLabels Γ Ts)
    (hboxcons : ∀ (l : Option Label) (fa : Ty_param → FieldDesc) (T : Ty_param),
      SubField (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2)
    (hflatr : RowNoNested r) (hflatp : RowNoNested p) :
    SemSubRow r p Γ ↔
      ∀ l₀ ∈ rowLabels r ++ rowLabels p ++ coupledBoundLabels Γ Ts ++ [lf],
        ∀ c ∈ coupledCornerAssignsSel Γ (some l₀) (cornersFor Γ r p Ts (some l₀)) Ts dflt,
          SubField (rowFieldAt c (some l₀) r) (rowFieldAt c (some l₀) p) :=
  semSubRow_iff_coupledCornersSel r p Γ Ts (fun l => cornersFor Γ r p Ts l) dflt lf
    hnodup htopo hclosed hr hp hdecl hTs_all hground hcons hconsist hdflt hrelr hrelp hlf hboxcons
    (fun l₀ _ T _ => cornersFor_adequate Γ r p Ts (some l₀) hflatr hflatp T)

/- ---------------------------------------------------------------------------------------------- -/
/- ## 72. Liveness pruning: a non-live parameter can be dropped from the enumeration               -/
/- ---------------------------------------------------------------------------------------------- -/

/-- **Liveness pruning.**  A *free* parameter (no parameter in `Ts'` depends on it) that is live in
    neither row can be removed from the enumeration list altogether without changing the per-label
    check.  The implementation prunes exactly these — its `ty_params_topo` is the live closure, omitting
    such parameters.  The check is unchanged because the parameter's field never reaches either
    projection (`rowFieldAt_liveAt_irrel` on both sides), so every `(T :: Ts')`-corner agrees with an
    `Ts'`-corner off `T` (`match_off_T`) at an equal goal value.

    (The `cornersFor` selector already cuts such a parameter to a single corner — `¬ RowLiveAt`
    implies `¬ RowLiveAtR`, so the masking branch fires — which has the same cost; this lemma is the
    list-level form, matching the implementation's literal omission.) -/
theorem goalcheck_drop_live (Γ : TyParamEnv) (l : Option Label) (r p : Row)
    (T : Ty_param) (Ts' : List Ty_param)
    (hnodup' : Ts'.Nodup) (htopo' : TopoSorted Γ Ts') (hTnotin : T ∉ Ts')
    (hfree : ∀ U ∈ Ts', ¬ DependsOn Γ U T)
    (hliver : ¬ RowLiveAt l T r) (hlivep : ¬ RowLiveAt l T p)
    (hflatr : RowNoNested r) (hflatp : RowNoNested p)
    (fa : Ty_param → FieldDesc)
    (hboxcons : SubField (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2) :
    (∀ c ∈ coupledCornerAssigns Γ l (T :: Ts') fa, goalAt l r p c) ↔
    (∀ c ∈ coupledCornerAssigns Γ l Ts' fa, goalAt l r p c) := by
  -- the goal is the same at two assignments differing only at the non-live `T`
  have hindep : ∀ {c c₀ : Ty_param → FieldDesc}, (∀ β, β ≠ T → c β = c₀ β) →
      (goalAt l r p c ↔ goalAt l r p c₀) := by
    intro c c₀ hag
    show SubField (rowFieldAt c l r) (rowFieldAt c l p)
       ↔ SubField (rowFieldAt c₀ l r) (rowFieldAt c₀ l p)
    rw [rowFieldAt_liveAt_irrel hag r hflatr hliver, rowFieldAt_liveAt_irrel hag p hflatp hlivep]
  have hlo_mem : (fieldBoundsAt Γ fa l T).1 ∈
      rigidCorners (fieldBoundsAt Γ fa l T).1 (fieldBoundsAt Γ fa l T).2 := by
    have h := mem_rigidCorners_lo (subField_refl (fieldBoundsAt Γ fa l T).1) hboxcons
    rwa [setBase_self] at h
  constructor
  · -- forward: a dropped-list corner matches the `box.1`-branch corner off `T`
    intro Hfull ct hct
    have hct' : ct ∈ coupledCornerAssigns Γ l Ts' (Function.update fa T (fa T)) := by
      rw [Function.update_eq_self]; exact hct
    obtain ⟨c₀, hc₀mem, hag, _, _⟩ :=
      match_off_T Γ l Ts' hnodup' htopo' T hTnotin hfree fa (fa T) (fieldBoundsAt Γ fa l T).1 hct'
    exact (hindep hag).mpr (Hfull c₀ (by
      rw [coupledCornerAssigns, List.mem_flatMap]; exact ⟨_, hlo_mem, hc₀mem⟩))
  · -- backward: a `(T :: Ts')`-corner matches the dropped-list corner off `T`
    intro Hdrop c hc
    rw [coupledCornerAssigns, List.mem_flatMap] at hc
    obtain ⟨d, _, hcd⟩ := hc
    obtain ⟨c₀, hc₀mem, hag, _, _⟩ :=
      match_off_T Γ l Ts' hnodup' htopo' T hTnotin hfree fa d (fa T) hcd
    rw [Function.update_eq_self] at hc₀mem
    exact (hindep hag).mpr (Hdrop c₀ hc₀mem)

/- ---------------------------------------------------------------------------------------------- -/
/- ## 73. Ground (fixed-box) corner cuts, read directly                                            -/
/- ---------------------------------------------------------------------------------------------- -/

/-! When every parameter's bound rows are *ground* (mention no parameters) the field box
`fieldBoundsAt Γ g l α` does not depend on the assignment `g`, so the corner enumeration is the
*fixed-box* cartesian `cornerAssigns` (§37) rather than the threaded `coupledCornerAssigns`.  Over a
fixed box the optimization reads off in one step, with none of the topological threading the coupled
case needs — and masking is *unrestricted*: an always-required masker is just a parameter whose
(fixed) box upper is `Req`, no assignment-quantifier.  These per-parameter cut lemmas are that clean
form; iterating them over a parameter list is the same peel the coupled `goalcheck_sel_iff` performs in
general. -/

/-- **Upper-endpoint cut (fixed box).**  If the super-row is independent of `T` across the box corners
    (`hpindep` — supplied below by non-liveness or masking), then checking only the corners that pin
    `T` to its upper endpoint suffices: the sub side is monotone in `T`, so the upper endpoint is the
    worst case. -/
theorem cornerAssigns_pin_hi (l : Option Label) (r p : Row)
    (box : Ty_param → FieldDesc × FieldDesc) (dflt : Ty_param → FieldDesc)
    (Ts : List Ty_param) (hnodup : Ts.Nodup) (T : Ty_param) (hT : T ∈ Ts)
    (hboxcons : ∀ U, SubField (box U).1 (box U).2)
    (hpindep : ∀ c : Ty_param → FieldDesc, (∀ U ∈ Ts, c U ∈ rigidCorners (box U).1 (box U).2) →
       rowFieldAt c l p = rowFieldAt (Function.update c T (box T).2) l p)
    (Hhi : ∀ c ∈ cornerAssigns box dflt Ts, c T = (box T).2 → goalAt l r p c) :
    ∀ c ∈ cornerAssigns box dflt Ts, goalAt l r p c := by
  intro c hc
  obtain ⟨hcin, hcoff⟩ := (mem_cornerAssigns Ts hnodup c).mp hc
  have hhi_mem : (box T).2 ∈ rigidCorners (box T).1 (box T).2 := by
    have h := mem_rigidCorners_hi (hboxcons T) (subField_refl (box T).2); rwa [setBase_self] at h
  -- the upper-pinned corner is again a corner
  have hc'mem : Function.update c T (box T).2 ∈ cornerAssigns box dflt Ts :=
    (mem_cornerAssigns Ts hnodup _).mpr ⟨fun U hU => by
        by_cases hUT : U = T
        · subst hUT; rw [Function.update_self]; exact hhi_mem
        · rw [Function.update_of_ne hUT]; exact hcin U hU,
      fun U hU => by rw [Function.update_of_ne (by rintro rfl; exact hU hT)]; exact hcoff U hU⟩
  have hGc' : goalAt l r p (Function.update c T (box T).2) :=
    Hhi _ hc'mem (by rw [Function.update_self])
  -- transport: the sub side grows to the pinned value, the super side is unchanged
  have hmono : ∀ β, SubField (c β) (Function.update c T (box T).2 β) := by
    intro β; by_cases hβ : β = T
    · rw [hβ, Function.update_self]; exact (mem_rigidCorners (hcin T hT)).2
    · rw [Function.update_of_ne hβ]; exact subField_refl _
  show SubField (rowFieldAt c l r) (rowFieldAt c l p)
  rw [hpindep c hcin]
  exact subField_trans (rowFieldAt_mono hmono l r) hGc'

/-- **Lower-endpoint cut (fixed box).**  Mirror of `cornerAssigns_pin_hi`: if the sub-row is
    independent of `T`, checking only the lower-endpoint corners suffices (the super side is monotone). -/
theorem cornerAssigns_pin_lo (l : Option Label) (r p : Row)
    (box : Ty_param → FieldDesc × FieldDesc) (dflt : Ty_param → FieldDesc)
    (Ts : List Ty_param) (hnodup : Ts.Nodup) (T : Ty_param) (hT : T ∈ Ts)
    (hboxcons : ∀ U, SubField (box U).1 (box U).2)
    (hrindep : ∀ c : Ty_param → FieldDesc, (∀ U ∈ Ts, c U ∈ rigidCorners (box U).1 (box U).2) →
       rowFieldAt c l r = rowFieldAt (Function.update c T (box T).1) l r)
    (Hlo : ∀ c ∈ cornerAssigns box dflt Ts, c T = (box T).1 → goalAt l r p c) :
    ∀ c ∈ cornerAssigns box dflt Ts, goalAt l r p c := by
  intro c hc
  obtain ⟨hcin, hcoff⟩ := (mem_cornerAssigns Ts hnodup c).mp hc
  have hlo_mem : (box T).1 ∈ rigidCorners (box T).1 (box T).2 := by
    have h := mem_rigidCorners_lo (subField_refl (box T).1) (hboxcons T); rwa [setBase_self] at h
  have hc'mem : Function.update c T (box T).1 ∈ cornerAssigns box dflt Ts :=
    (mem_cornerAssigns Ts hnodup _).mpr ⟨fun U hU => by
        by_cases hUT : U = T
        · subst hUT; rw [Function.update_self]; exact hlo_mem
        · rw [Function.update_of_ne hUT]; exact hcin U hU,
      fun U hU => by rw [Function.update_of_ne (by rintro rfl; exact hU hT)]; exact hcoff U hU⟩
  have hGc' : goalAt l r p (Function.update c T (box T).1) :=
    Hlo _ hc'mem (by rw [Function.update_self])
  have hmono : ∀ β, SubField (Function.update c T (box T).1 β) (c β) := by
    intro β; by_cases hβ : β = T
    · rw [hβ, Function.update_self]; exact (mem_rigidCorners (hcin T hT)).1
    · rw [Function.update_of_ne hβ]; exact subField_refl _
  show SubField (rowFieldAt c l r) (rowFieldAt c l p)
  rw [hrindep c hcin]
  exact subField_trans hGc' (rowFieldAt_mono hmono l p)

/-- Non-liveness discharges the super-side independence: `T` not live in the super-row leaves its field
    unchanged by any move at `T` (`rowFieldAt_liveAt_irrel`).  This is the free-single-side `[upper]`
    cut, fixed-box form. -/
theorem cornerAssigns_pin_hi_notLive (l : Option Label) (r p : Row)
    (box : Ty_param → FieldDesc × FieldDesc) (dflt : Ty_param → FieldDesc)
    (Ts : List Ty_param) (hnodup : Ts.Nodup) (T : Ty_param) (hT : T ∈ Ts)
    (hboxcons : ∀ U, SubField (box U).1 (box U).2)
    (hflatp : RowNoNested p) (hlivep : ¬ RowLiveAt l T p)
    (Hhi : ∀ c ∈ cornerAssigns box dflt Ts, c T = (box T).2 → goalAt l r p c) :
    ∀ c ∈ cornerAssigns box dflt Ts, goalAt l r p c :=
  cornerAssigns_pin_hi l r p box dflt Ts hnodup T hT hboxcons
    (fun c _ => rowFieldAt_liveAt_irrel (fun β hβ => by rw [Function.update_of_ne hβ]) p hflatp hlivep)
    Hhi

/-- Masking discharges the super-side independence **unrestricted**: `T` masked in the super-row by a
    parameter whose *fixed* box upper is `Req` (an always-required masker — no assignment-quantifier,
    since the box is fixed) leaves the super field unchanged (`rowFieldAt_liveAtR_irrel`).  The masker's
    required value comes from its box corner (`subField_isReq`).  This is the masking `[upper]` cut, in
    full — the definite/assignment-dependent split of the coupled case does not arise here. -/
theorem cornerAssigns_pin_hi_masked (l : Option Label) (r p : Row)
    (box : Ty_param → FieldDesc × FieldDesc) (dflt : Ty_param → FieldDesc)
    (Ts : List Ty_param) (hnodup : Ts.Nodup) (T : Ty_param) (hT : T ∈ Ts)
    (hboxcons : ∀ U, SubField (box U).1 (box U).2)
    (hflatp : RowNoNested p) (hrelp : ∀ α, rowMentions p α → α ∈ Ts)
    (hmaskp : ¬ RowLiveAtR (fun u => rowMentions p u ∧ u ≠ T ∧ (box u).2.isReq = true) l T p)
    (Hhi : ∀ c ∈ cornerAssigns box dflt Ts, c T = (box T).2 → goalAt l r p c) :
    ∀ c ∈ cornerAssigns box dflt Ts, goalAt l r p c :=
  cornerAssigns_pin_hi l r p box dflt Ts hnodup T hT hboxcons
    (fun c hcin => rowFieldAt_liveAtR_irrel _ (fun β hβ => by rw [Function.update_of_ne hβ])
      (fun u hu => subField_isReq (mem_rigidCorners (hcin u (hrelp u hu.1))).2 hu.2.2)
      (fun u hu => hu.2.1) p hflatp hmaskp)
    Hhi

end Splat
