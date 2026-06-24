import Splat.Syntax

/-!
# Declarative subtyping relations and the `mergeField` algebra

The declarative subtyping relations `SubBase`/`SubField`/`SubField_row` (mutual), their
reflexivity and transitivity, monotonicity of `mergeField`/`mergeSimple`, and the
union/`mergeField` algebra used later by the corner reduction.
-/

namespace Splat

/- -------------------------------------------------------------------------- -/
/- ## Declarative subtyping relations                                         -/
/- -------------------------------------------------------------------------- -/

/-
  `SubBase`, `SubField`, `SubField_row` are mutually recursive:
  * `SubBase.shape_sub` builds a shape subtyping out of a `SubField_row`;
  * `SubField` carries a `SubBase` between the two field types;
  * `SubField_row` lifts `SubField` pointwise over every label.

  Why a `Prop`-valued inductive *relation* rather than a `Base → Base → Bool` decision
  function?  These relations are the declarative *specification* — the meaning of subtyping —
  not an algorithm:
  * They are not syntax-directed: `refl`/`trans`/`union_comm` are primitive rules, and `trans`
    (the cut rule) has no decreasing argument, so this cannot be a terminating `Bool` recursion
    as stated.  (Turning it into a terminating checker is the work of the decidability layer.)
  * Soundness is proved by recursion on the *derivation* (the mutual recursor `SubBase.rec`):
    we need the proof term as evidence to analyse.  A `Bool` returning `true` carries none.
  * The spec quantifies infinitely — `SubField_row` over all labels, and the semantic subrow
    later over all compatible ground environments — which is fine in `Prop` but not directly
    `Bool`-computable.
  The executable side is recovered separately as a `Decidable (SubBase t u)` instance, which
  yields `decide : Bool` together with `decide = true ↔ SubBase t u` — so we get both a meaning
  and a checker, provably equivalent, instead of conflating them.
-/
mutual

  /-- Subtyping on base types — the declarative lattice: `bot` at the bottom, `top` at the
      top, `union` the join, and `shape` covariant in its row.  This is the *specification*:
      it states the laws directly (including `refl`/`trans`/`union_comm`), and the decision
      procedure later is proved to decide exactly this relation. -/
  inductive SubBase : Base → Base → Prop where
    | refl        : SubBase t t
    | top         : SubBase t .top
    | bot         : SubBase .bot t
    | union_left  : SubBase t (.union t u)
    | union_right : SubBase u (.union t u)
    | union_comm  : SubBase (.union t u) (.union u t)
    | union_sub   : SubBase t v → SubBase u v → SubBase (.union t u) v
    | trans       : SubBase t u → SubBase u v → SubBase t v
    | shape_sub   : SubField_row r p →
                      SubBase (.shape (.simple r.known r.unknown))
                              (.shape (.simple p.known p.unknown))

  /-- Subfield relation.  A sub field must be at least as required (`Req ≤ Opt`) and its type
      a subtype.  There is deliberately no `opt_req` rule: an optional field can never refine
      to a required one. -/
  inductive SubField : FieldDesc → FieldDesc → Prop where
    | req_req : SubBase t u → SubField (.req t) (.req u)
    | opt_opt : SubBase t u → SubField (.opt t) (.opt u)
    | req_opt : SubBase t u → SubField (.req t) (.opt u)

  /-- Pointwise subrow on simple rows: every label's projection is a subfield.  Quantifying
      over *all* labels also pins the `unknown` bound, since any absent label projects to it. -/
  inductive SubField_row : SimpleRow → SimpleRow → Prop where
    | mk : (∀ l, SubField (proj r l) (proj p l)) → SubField_row r p
end

/-- Extract the pointwise condition witnessed by a `SubField_row`. -/
def SubField_row.at (h : SubField_row r p) (l : Label) : SubField (proj r l) (proj p l) :=
  match h with | .mk f => f l

/- -------------------------------------------------------------------------- -/
/- ## Reflexivity                                                             -/
/- -------------------------------------------------------------------------- -/

-- `SubBase` reflexivity is the constructor `SubBase.refl`; the field/row versions lift it.

/-- Reflexivity of `SubField`. -/
theorem subField_refl (d : FieldDesc) : SubField d d :=
  -- pick the matching constructor for each requiredness, with `SubBase.refl` on the type
  match d with
  | .req _ => .req_req .refl
  | .opt _ => .opt_opt .refl

/-- Reflexivity of `SubField_row`. -/
theorem SubField_row.refl (r : SimpleRow) : SubField_row r r :=
  .mk fun l => subField_refl (proj r l)

/- -------------------------------------------------------------------------- -/
/- ## Transitivity                                                            -/
/- -------------------------------------------------------------------------- -/

-- `SubBase` transitivity is the constructor `SubBase.trans`.

/-- Transitivity of `SubField`. -/
theorem subField_trans {d1 d2 d3 : FieldDesc}
    (h1 : SubField d1 d2) (h2 : SubField d2 d3) : SubField d1 d3 := by
  -- Case on both proofs.  The shared middle descriptor `d2` forces its requiredness to agree,
  -- so only four of the nine pairings are inhabited; each composes the carried base
  -- subtypings with `SubBase.trans`.  (Lean rules the other five out by the index mismatch.)
  match h1, h2 with
  | .req_req ht1, .req_req ht2 => exact .req_req (.trans ht1 ht2)
  | .req_req ht1, .req_opt ht2 => exact .req_opt (.trans ht1 ht2)
  | .opt_opt ht1, .opt_opt ht2 => exact .opt_opt (.trans ht1 ht2)
  | .req_opt ht1, .opt_opt ht2 => exact .req_opt (.trans ht1 ht2)

/-- Transitivity of `SubField_row`. -/
theorem SubField_row.trans {r r' r'' : SimpleRow}
    (h1 : SubField_row r r') (h2 : SubField_row r' r'') : SubField_row r r'' :=
  -- pointwise: chain the two subfields at each label
  .mk fun l => subField_trans (h1.at l) (h2.at l)

/- -------------------------------------------------------------------------- -/
/- ## Monotonicity of `mergeField`                                            -/
/- -------------------------------------------------------------------------- -/

/-- `union` is monotone in both arguments: send each component into the target union (via
    `union_left`/`union_right`) and combine with `union_sub`. -/
theorem subBase_union_mono {asub asup bsub bsup : Base}
    (ha : SubBase asub asup) (hb : SubBase bsub bsup) : SubBase (.union asub bsub) (.union asup bsup) :=
  .union_sub -- If asub <: (asup|bsup) and bsub <: (asup|bsup) then (asub|bsub) <: (asup|bsup)
    (.trans ha .union_left)  -- asub <: asup <: (asup|bsup)
    (.trans hb .union_right) -- bsub <: bsup <: (asup|bsup)

/-- `mergeField` is monotone in both arguments w.r.t. `SubField` — the per-label engine that
    makes the whole splat/corner machinery monotone in each rigid's field value. -/
theorem mergeField_mono {fdl_sub fdl_sup fdr_sub fdr_sup : FieldDesc}
    (hl : SubField fdl_sub fdl_sup) (hr : SubField fdr_sub fdr_sup) :
    SubField (mergeField fdl_sub fdr_sub) (mergeField fdl_sup fdr_sup) := by
  -- Case on the RIGHT pair first: `mergeField` is right-biased (a `Req` on the right wins).
  match fdr_sub, fdr_sup, hr with
  | .req t, .req t', .req_req ht =>
    -- right is `Req`: `mergeField _ (.req _) = .req _` discards its left argument (rightmost-
    -- wins).  Both goal merges have a `Req` right field, so each collapses to its right field
    -- and the left subtyping `hl` is never used.
    show SubField (.req t) (.req t')
    exact .req_req ht

  | .opt t, .opt t', .opt_opt ht =>
    -- right is `Opt`: the merge keeps the LEFT requiredness and unions the types;
    -- case on the left to read that requiredness off, then union-monotonicity finishes
    match fdl_sub, fdl_sup, hl with
    | .req u, .req u', .req_req hu =>
      show SubField (.req (.union u t)) (.req (.union u' t'))
      exact .req_req (subBase_union_mono hu ht)
    | .req u, .opt u', .req_opt hu =>
      show SubField (.req (.union u t)) (.opt (.union u' t'))
      exact .req_opt (subBase_union_mono hu ht)
    | .opt u, .opt u', .opt_opt hu =>
      show SubField (.opt (.union u t)) (.opt (.union u' t'))
      exact .opt_opt (subBase_union_mono hu ht)

  | .req t, .opt t', .req_opt ht =>
    -- right goes `Req t ↦ Opt t'`: the LEFT merge (right `Req t`) is masked to `.req t`, while
    -- the RIGHT merge (right `Opt t'`) unions in `t'`.  In every left-case the result type only
    -- grows, via `ht : SubBase t t'` composed with `union_right`.
    match fdl_sub, fdl_sup, hl with
    | .req u, .req u', .req_req hu =>
      show SubField (.req t) (.req (.union u' t'))
      exact .req_req (.trans ht .union_right)
    | .req u, .opt u', .req_opt hu =>
      show SubField (.req t) (.opt (.union u' t'))
      exact .req_opt (.trans ht .union_right)
    | .opt u, .opt u', .opt_opt hu =>
      show SubField (.req t) (.opt (.union u' t'))
      exact .req_opt (.trans ht .union_right)

/-- `mergeSimple` is monotone w.r.t. `SubField_row` — the whole-row corollary of
    `mergeField_mono`.  Because `proj` distributes over `mergeSimple` (`proj_mergeSimple`),
    each label reduces to a `mergeField` of the two sides' projections, where `mergeField_mono`
    applies pointwise. -/
theorem mergeSimple_mono {lsub lsup rsub rsup : SimpleRow}
    (hl : SubField_row lsub lsup) (hr : SubField_row rsub rsup) :
    SubField_row (mergeSimple lsub rsub) (mergeSimple lsup rsup) := by
  -- it suffices to compare projections at every label
  apply SubField_row.mk
  intro lbl
  -- push `proj` through both merges, turning each into a `mergeField` of projections
  rw [proj_mergeSimple, proj_mergeSimple]
  -- then merge-monotonicity finishes, fed the left and right pointwise subfields
  exact mergeField_mono (hl.at lbl) (hr.at lbl)

/- -------------------------------------------------------------------------- -/
/- ## Monotonicity of `evalRow` in the ground environment                     -/
/- -------------------------------------------------------------------------- -/

/-- A left fold of `mergeSimple` is monotone in its accumulator and pointwise in the merged
    rows. This is the per-splat engine: a splat's evaluation is exactly such a fold, so it
    inherits monotonicity in the environment. -/
theorem foldl_mergeSimple_mono {α : Type} (f g : α → SimpleRow)
    (hfg : ∀ a, SubField_row (f a) (g a)) :
    ∀ (es : List α) {init init' : SimpleRow}, SubField_row init init' →
      SubField_row (es.foldl (fun acc a => mergeSimple acc (f a)) init)
                   (es.foldl (fun acc a => mergeSimple acc (g a)) init')
  | [],      _, _, hinit => hinit
  | _ :: es, _, _, hinit =>
    -- the accumulator advances one step by `mergeSimple _ (f/g a)`, still monotone by
    -- `mergeSimple_mono`; recurse on the tail with the advanced accumulators
    foldl_mergeSimple_mono f g hfg es (mergeSimple_mono hinit (hfg _))

/-- Evaluating one splat element is monotone in the environment: an inline simple row ignores
    ρ (so the two evaluations are equal, hence reflexively related), and a rigid parameter is
    just looked up, inheriting `ρ n ≤ ρ' n`. -/
theorem evalElem_mono {ρ ρ' : GEnv} (h : ∀ n, SubField_row (ρ n) (ρ' n)) :
    ∀ e : SplatElem, SubField_row (evalElem ρ e) (evalElem ρ' e)
  | .simple fs u => SubField_row.refl (normalize fs u)   -- independent of ρ
  | .rigid n     => h n                                  -- the looked-up bound

/-- Evaluating a splat is monotone in the environment. -/
theorem evalSplat_mono {ρ ρ' : GEnv} (h : ∀ n, SubField_row (ρ n) (ρ' n)) :
    ∀ es : List SplatElem, SubField_row (evalSplat ρ es) (evalSplat ρ' es)
  | []      => SubField_row.refl emptyRow                -- both sides are the empty row
  | e :: es =>
    -- `evalSplat ρ (e :: es)` folds `mergeSimple` over `es` starting from `evalElem ρ e`,
    -- so the splat fold is monotone elementwise via `evalElem_mono`
    foldl_mergeSimple_mono (evalElem ρ) (evalElem ρ')
      (fun a => evalElem_mono h a) es (evalElem_mono h e)

/-- `evalRow` is monotone in the ground environment: if `ρ n ≤ ρ' n` (as `SubField_row`) for
    every rigid parameter, then `evalRow ρ r ≤ evalRow ρ' r`.  This lets the corner machinery
    vary one rigid's value and track its effect on the whole evaluated row. -/
theorem evalRow_mono {ρ ρ' : GEnv} (h : ∀ n, SubField_row (ρ n) (ρ' n)) :
    ∀ r : Row, SubField_row (evalRow ρ r) (evalRow ρ' r)
  | .simple fs u => SubField_row.refl (normalize fs u)   -- a bare simple row ignores ρ
  | .splat es    => evalSplat_mono h es

end Splat
