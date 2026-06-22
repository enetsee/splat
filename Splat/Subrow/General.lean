import Splat.Subrow.Decide

/-!
# Subrow for GENERAL (interdependent) row bounds — generalisation in progress

`Splat.Subrow.Decide` proves `SemSubRow` decidable only under `hground` (every rigid bound
evaluates `ρ`-independently = ground).  The OCaml reference (`scratch/subtyping.ml`) now
decides the GENERAL case — a rigid's bound may mention other rigids (`|| <: T <: |S|`) — via
RECURSIVE CORNERS in topological order: a rigid's per-label box `[proj⟦lb⟧, proj⟦ub⟧]` is
computed under the already-chosen corner values of the rigids its bounds mention.

This file ports that generalisation to Lean.  The per-label FRAME below is already general
(it never used `hground`).  What remains is per-label CORNER-DETERMINACY for *coupled* boxes,
which splits into two unequal directions:

* **Completeness** (`SemSubRow → corners`, the witness direction — where `hground` was used):
  a failing recursive corner is realised by a `Compatible` witness `ρ` built in topological
  order.  No `hground` needed — tractable.
* **Soundness** (`corners → SemSubRow`, the `peel_all` direction): a fully-substituted
  topological corner can name a rigid more than once (a rigid in another rigid's bound, both
  appearing in the rows).  The MULTI-occurrence corner reduction is now available: `extract_full`
  no longer assumes `≤1` occurrence — a second `mergeSelf` on an `.aff` *is* affine up to
  `FEquiv` (`FCmb.mergeSelf_app`; the `b` term absorbs into `A`, both only mattering on `opt`
  inputs).  So `peel_all` covers repeated rigids.  What remains for the *coupled* general
  soundness is threading the topological recursion so each rigid's box is taken under the
  already-chosen outer corners (varying a rigid that also occurs inside another rigid's
  assigned value) — the remaining hard core.
-/

namespace Splat

/-- **Per-label frame (general).**  `SemSubRow` is equivalent to the per-label symbolic
    obligation holding under every compatible environment's rigid-assignment.  Both
    directions are the existing `fieldAt_of_semSubRow` / `semSubRow_of_fieldAt`, *neither* of
    which uses `hground` — so this reduction holds for arbitrary (interdependent) bounds. -/
theorem semSubRow_iff_perLabel (r s : Row) (Γ : Env) :
    SemSubRow r s Γ ↔
      ∀ ρ, Compatible ρ Γ → ∀ l,
        SubField (rowFieldAt (fun n => proj (ρ n) l) l r)
                 (rowFieldAt (fun n => proj (ρ n) l) l s) :=
  ⟨fun h ρ hc l => fieldAt_of_semSubRow h ρ hc l, fun H => semSubRow_of_fieldAt H⟩

/-- The per-label **coupled box** for rigid `T` under a symbolic rigid-assignment `g`: its
    bound rows projected at `l`, *using `g` for the rigids those bounds mention*.  For ground
    bounds this is `g`-independent (the old `box`); in general it couples to the other rigids'
    fields — which is exactly what the topological recursion threads.  An unbounded rigid
    (absent from `Γ`) gets the full field lattice `[req ⊥, opt ⊤]`. -/
def boxAt (Γ : Env) (g : RowParam → FieldDesc) (l : Label) (T : RowParam) : FieldDesc × FieldDesc :=
  match Γ.lookup T with
  | some (lb, ub) => (rowFieldAt g l lb, rowFieldAt g l ub)
  | none => (.req .bot, .opt .top)

/-- **Compatible ⇒ in its coupled box (general).**  Under any compatible `ρ`, each bounded
    rigid's field at `l` lies in its coupled box evaluated under `ρ`'s own assignment.  This
    generalises `compatible_proj` to bound rows that mention other rigids, and needs no
    `hground`: `rowFieldAt` under `ρ`'s assignment *is* `proj ⟦·⟧ρ` (`rowFieldAt_eval`). -/
theorem compatible_inBox {ρ : GEnv} {Γ : Env} (hc : Compatible ρ Γ) (l : Label) {T : RowParam}
    {lb ub : Row} (he : Γ.lookup T = some (lb, ub)) :
    SubField (boxAt Γ (fun n => proj (ρ n) l) l T).1 (proj (ρ T) l)
      ∧ SubField (proj (ρ T) l) (boxAt Γ (fun n => proj (ρ n) l) l T).2 := by
  obtain ⟨h1, h2⟩ := compatible_proj hc he l
  simp only [boxAt, he]
  rw [rowFieldAt_eval, rowFieldAt_eval]
  exact ⟨h1, h2⟩

/-! ## Toward the completeness witness — `evalRow` congruence

The topological witness sets `ρc T = rowUpdate (evalRow ρc ub_T) l₀ (corner)` in dependency
order.  Self-consistency rests on: `evalRow ρ r` reads `ρ` only at the rigids `r` actually
names — so a rigid's bound (mentioning only *earlier* rigids) is unaffected by *later*
updates to the witness env. -/

/-- `evalElem` depends on `ρ` only at the rigid it names. -/
theorem evalElem_congr {ρ ρ' : GEnv} {e : SpreadElem} (h : ∀ n, e = .rowparam n → ρ n = ρ' n) :
    evalElem ρ e = evalElem ρ' e := by
  cases e with
  | simpleElem fs u => rfl
  | rowparam n => exact h n rfl

/-- The `mergeSimple` left-fold agrees on envs agreeing at the elements' rigids. -/
theorem foldl_mergeSimple_congr {ρ ρ' : GEnv} :
    ∀ (es : List SpreadElem) {init init' : SimpleRow}, init = init' →
      (∀ n, (SpreadElem.rowparam n) ∈ es → ρ n = ρ' n) →
      es.foldl (fun acc e => mergeSimple acc (evalElem ρ e)) init
        = es.foldl (fun acc e => mergeSimple acc (evalElem ρ' e)) init'
  | [], _, _, hinit, _ => hinit
  | e :: es, _, _, hinit, h => by
    simp only [List.foldl_cons]
    refine foldl_mergeSimple_congr es ?_ (fun n hn => h n (List.mem_cons_of_mem _ hn))
    rw [hinit, evalElem_congr (fun n he => h n (he ▸ List.mem_cons_self))]

theorem evalSpread_congr {ρ ρ' : GEnv} : ∀ (es : List SpreadElem),
    (∀ n, (SpreadElem.rowparam n) ∈ es → ρ n = ρ' n) → evalSpread ρ es = evalSpread ρ' es
  | [], _ => rfl
  | e :: es, h => by
    show es.foldl (fun acc e => mergeSimple acc (evalElem ρ e)) (evalElem ρ e)
       = es.foldl (fun acc e => mergeSimple acc (evalElem ρ' e)) (evalElem ρ' e)
    exact foldl_mergeSimple_congr es
      (evalElem_congr (fun n he => h n (he ▸ List.mem_cons_self)))
      (fun n hn => h n (List.mem_cons_of_mem _ hn))

/-- **`evalRow` congruence:** evaluation reads `ρ` only at the rigids the row names. -/
theorem evalRow_congr {ρ ρ' : GEnv} : ∀ (r : Row),
    (∀ n elems, r = .spread elems → (SpreadElem.rowparam n) ∈ elems → ρ n = ρ' n) →
      evalRow ρ r = evalRow ρ' r
  | .simple _ _, _ => rfl
  | .spread elems, h => evalSpread_congr elems (fun n hn => h n elems rfl hn)

/-! ## Completeness witness — the topological env builder

For the *general* (coupled) case the completeness witness can no longer be the ground
`ρ₀`-overridden env of `Splat.Subrow.Decide`: a rigid's bound may mention other rigids, so
the witness must be built in dependency order.  `buildEnv` folds over a topologically sorted
rigid list, setting each rigid to its upper bound (evaluated under the already-built prefix)
with its field at the failing label `l₀` overridden to the chosen corner.  Acyclicity
(`TopoUb`: a rigid's upper bound names only earlier rigids) makes the fold self-consistent
(`buildEnv_self`): the value finalised for a rigid is unchanged by later updates. -/

/-- The rigids a row names (its `rowparam` spread elements). -/
def Row.mentions : Row → RowParam → Prop
  | .spread elems, n => (SpreadElem.rowparam n) ∈ elems
  | .simple _ _, _ => False

/-- `evalRow_congr` phrased via `Row.mentions`. -/
theorem evalRow_congr_mentions {ρ ρ' : GEnv} (r : Row)
    (h : ∀ n, r.mentions n → ρ n = ρ' n) : evalRow ρ r = evalRow ρ' r := by
  refine evalRow_congr r (fun n elems he hn => ?_)
  apply h; rw [he]; exact hn

/-- `rowFieldAt_congr` phrased via `Row.mentions`. -/
theorem rowFieldAt_congr_mentions {g g' : RowParam → FieldDesc} {l : Label} (r : Row)
    (h : ∀ n, r.mentions n → g n = g' n) : rowFieldAt g l r = rowFieldAt g' l r := by
  refine rowFieldAt_congr r (fun n elems he hn => ?_)
  apply h; rw [he]; exact hn

/-- The upper bound row of `T` in `Γ` (a `Top` row if `T` is unbounded). -/
def ubOf (Γ : Env) (T : RowParam) : Row :=
  match Γ.lookup T with
  | some (_, ub) => ub
  | none => .simple [] .top

/-- **Topological env builder.**  Fold over the rigid list, setting each `T` to its upper
    bound (under the prefix already built) with its field at `l₀` overridden to `corner T`. -/
def buildEnv (Γ : Env) (l₀ : Label) (corner : RowParam → FieldDesc)
    (Ts : List RowParam) (base : GEnv) : GEnv :=
  Ts.foldl
    (fun ρ T => Function.update ρ T (rowUpdate (evalRow ρ (ubOf Γ T)) l₀ (corner T))) base

theorem buildEnv_cons (Γ : Env) (l₀ : Label) (corner : RowParam → FieldDesc)
    (T : RowParam) (Ts : List RowParam) (ρ : GEnv) :
    buildEnv Γ l₀ corner (T :: Ts) ρ
      = buildEnv Γ l₀ corner Ts
          (Function.update ρ T (rowUpdate (evalRow ρ (ubOf Γ T)) l₀ (corner T))) := by
  simp only [buildEnv, List.foldl_cons]

/-- The builder leaves rigids outside the list untouched. -/
theorem buildEnv_eq_of_notMem (Γ : Env) (l₀ : Label) (corner : RowParam → FieldDesc) :
    ∀ (Ts : List RowParam) (ρ : GEnv) (T : RowParam), T ∉ Ts →
      buildEnv Γ l₀ corner Ts ρ T = ρ T
  | [], _, _, _ => rfl
  | U :: Us, ρ, T, hT => by
    have hTU : T ≠ U := by rintro rfl; exact hT List.mem_cons_self
    have hTUs : T ∉ Us := fun h => hT (List.mem_cons_of_mem _ h)
    rw [buildEnv_cons, buildEnv_eq_of_notMem Γ l₀ corner Us _ T hTUs,
        Function.update_of_ne hTU]

/-- **Topological condition (upper bounds).**  In the head-first fold order, each rigid's
    upper bound names only rigids *before* it — none in the suffix it heads. -/
def TopoUb (Γ : Env) : List RowParam → Prop
  | [] => True
  | T :: Ts => (∀ n, (ubOf Γ T).mentions n → n ∉ T :: Ts) ∧ TopoUb Γ Ts

/-- **Self-consistency of the builder.**  For acyclic (`TopoUb`) bounds, the finalised value
    of each rigid `T ∈ Ts` is its upper bound *under the full env* `buildEnv … Ts ρ` (not just
    the prefix), overridden at `l₀` — later updates do not change `T`'s bound, which names only
    earlier rigids (`evalRow_congr_mentions`). -/
theorem buildEnv_self (Γ : Env) (l₀ : Label) (corner : RowParam → FieldDesc) :
    ∀ (Ts : List RowParam), Ts.Nodup → TopoUb Γ Ts → ∀ (ρ : GEnv) (T : RowParam), T ∈ Ts →
      buildEnv Γ l₀ corner Ts ρ T
        = rowUpdate (evalRow (buildEnv Γ l₀ corner Ts ρ) (ubOf Γ T)) l₀ (corner T)
  | [], _, _, _, _, hT => by simp at hT
  | U :: Us, hnodup, htopo, ρ, T, hT => by
    obtain ⟨htopoU, htopoUs⟩ :
        (∀ n, (ubOf Γ U).mentions n → n ∉ U :: Us) ∧ TopoUb Γ Us := htopo
    have hUnotin : U ∉ Us := (List.nodup_cons.mp hnodup).1
    have hnodup' : Us.Nodup := (List.nodup_cons.mp hnodup).2
    rw [buildEnv_cons]
    rcases List.mem_cons.mp hT with rfl | hTUs
    · have heq : evalRow ρ (ubOf Γ T)
               = evalRow (buildEnv Γ l₀ corner Us
                   (Function.update ρ T (rowUpdate (evalRow ρ (ubOf Γ T)) l₀ (corner T))))
                   (ubOf Γ T) := by
        apply evalRow_congr_mentions
        intro n hn
        have hnotin := htopoU n hn
        rw [List.mem_cons, not_or] at hnotin
        rw [buildEnv_eq_of_notMem Γ l₀ corner Us _ n hnotin.2,
            Function.update_of_ne hnotin.1]
      rw [buildEnv_eq_of_notMem Γ l₀ corner Us _ T hUnotin, Function.update_self, ← heq]
    · exact buildEnv_self Γ l₀ corner Us hnodup' htopoUs _ T hTUs

/-- Under the builder, the symbolic projection at `l₀` of any row naming only rigids in `Ts`
    equals the projection under the chosen corner assignment `c` directly. -/
theorem rowFieldAt_buildEnv (Γ : Env) (l₀ : Label) (c : RowParam → FieldDesc)
    (Ts : List RowParam) (hnodup : Ts.Nodup) (htopo : TopoUb Γ Ts) (ρ : GEnv)
    (r : Row) (hr : ∀ n, r.mentions n → n ∈ Ts) :
    rowFieldAt (fun n => proj (buildEnv Γ l₀ c Ts ρ n) l₀) l₀ r = rowFieldAt c l₀ r := by
  apply rowFieldAt_congr_mentions
  intro n hn
  show proj (buildEnv Γ l₀ c Ts ρ n) l₀ = c n
  rw [buildEnv_self Γ l₀ c Ts hnodup htopo ρ n (hr n hn), proj_rowUpdate, if_pos rfl]

/-- **Completeness core (general).**  The general (coupled-bounds) analogue of
    `subrow_corner_complete`.  `hground` is gone: the `Compatible` witness `ρc` is the
    topological `buildEnv`, whose self-consistency (`buildEnv_self`) replaces the ground-bound
    assumption; the box is the *coupled* `boxAt Γ c l₀`.  Hypotheses: `Ts` is nodup, acyclic
    (`TopoUb`), and closed — it contains every `Γ`-param (`hTsΓ`), every rigid named by a bound
    (`hcloseLb`/`hcloseUb`), and every rigid of `r`/`s` (`hrelr`/`hrels`); bounds are consistent
    under *every* `ρ` (`hconsist`, the general replacement of the `ρ₀`-only `hconsist`). -/
theorem subrow_corner_complete_general (r s : Row) (Γ : Env) (Ts : List RowParam)
    (hnodup : Ts.Nodup) (htopo : TopoUb Γ Ts)
    (hTsΓ : ∀ T lb ub, Γ.lookup T = some (lb, ub) → T ∈ Ts)
    (hcloseLb : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ n, lb.mentions n → n ∈ Ts)
    (hcloseUb : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ n, ub.mentions n → n ∈ Ts)
    (hconsist : ∀ T lb ub, Γ.lookup T = some (lb, ub) → ∀ ρ,
        SubField_row (evalRow ρ lb) (evalRow ρ ub))
    (hrelr : ∀ n, r.mentions n → n ∈ Ts) (hrels : ∀ n, s.mentions n → n ∈ Ts)
    (hsem : SemSubRow r s Γ)
    (l₀ : Label) (c : RowParam → FieldDesc)
    (hcbox : ∀ T ∈ Ts, SubField (boxAt Γ c l₀ T).1 (c T) ∧ SubField (c T) (boxAt Γ c l₀ T).2) :
    SubField (rowFieldAt c l₀ r) (rowFieldAt c l₀ s) := by
  set ρc : GEnv := buildEnv Γ l₀ c Ts (fun _ => emptyRow) with hρc
  have hcompat : Compatible ρc Γ := by
    intro T lb ub he
    have hTTs : T ∈ Ts := hTsΓ T lb ub he
    have hubeq : ubOf Γ T = ub := by simp only [ubOf, he]
    have hself : ρc T = rowUpdate (evalRow ρc ub) l₀ (c T) := by
      have h := buildEnv_self Γ l₀ c Ts hnodup htopo (fun _ => emptyRow) T hTTs
      rw [hubeq] at h; rw [← hρc] at h; exact h
    have hubproj : proj (evalRow ρc ub) l₀ = rowFieldAt c l₀ ub := by
      have h := rowFieldAt_buildEnv Γ l₀ c Ts hnodup htopo (fun _ => emptyRow) ub
        (hcloseUb T lb ub he)
      rw [← hρc] at h; rw [← rowFieldAt_eval ρc l₀ ub]; exact h
    have hlbproj : proj (evalRow ρc lb) l₀ = rowFieldAt c l₀ lb := by
      have h := rowFieldAt_buildEnv Γ l₀ c Ts hnodup htopo (fun _ => emptyRow) lb
        (hcloseLb T lb ub he)
      rw [← hρc] at h; rw [← rowFieldAt_eval ρc l₀ lb]; exact h
    have hbox_eq : boxAt Γ c l₀ T = (rowFieldAt c l₀ lb, rowFieldAt c l₀ ub) := by
      simp only [boxAt, he]
    obtain ⟨hb1, hb2⟩ := hcbox T hTTs
    rw [hbox_eq] at hb1 hb2
    have hcons := hconsist T lb ub he ρc
    refine ⟨?_, ?_⟩
    · apply SubField_row.mk; intro l
      rw [hself, proj_rowUpdate]
      by_cases hl : l = l₀
      · rw [if_pos hl, hl, hlbproj]; exact hb1
      · rw [if_neg hl]; exact hcons.at l
    · rw [hself]; apply rowUpdate_le; rw [hubproj]; exact hb2
  have key := (hsem ρc hcompat).at l₀
  rw [← rowFieldAt_eval ρc l₀ r, ← rowFieldAt_eval ρc l₀ s] at key
  have hr' := rowFieldAt_buildEnv Γ l₀ c Ts hnodup htopo (fun _ => emptyRow) r hrelr
  have hs' := rowFieldAt_buildEnv Γ l₀ c Ts hnodup htopo (fun _ => emptyRow) s hrels
  rw [← hρc] at hr' hs'
  rw [hr', hs'] at key
  exact key

end Splat
