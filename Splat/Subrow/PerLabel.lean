import Splat.Subtyping

/-!
# The semantic subrow and its per-label form

The ground instantiation `GEnv := Ty_param → Base` (a universal instantiation of the type
parameters), the evaluation `evalRow` of a row under it, the `Compatible` predicate relating an
instantiation to a bounds environment `Γ`, and the semantic subrow `SemSubRow` — the ground truth
the corner decision is proved against.  The semantic subrow is then re-expressed as a *per-label*
condition (`semSubRow_iff_perLabel`, `rowFieldAt`), the form the corner enumeration consumes.

An instantiation grounds every type parameter: at base position by substitution, at spread position
by reading the row out of the shape it is sent to.  `evalRow` is two passes — `substBase` replaces
each `rigid α` by `ρ α`, then the `collapse…` family folds the resulting concrete splat into one
simple row.  `SubBase` itself is left ground (rigids opaque); the F-sub rule is recovered later,
purely on the decision side, as a shortcut for "holds under every instantiation".
-/

namespace Splat

/- ---------------------------------------------------------------------------------------------- -/
/- ## 12. Ground instantiation                                                                    -/
/- ---------------------------------------------------------------------------------------------- -/

/-- A ground instantiation: each rigid parameter to a closed base type. -/
abbrev GEnv := Ty_param → Base

/- Substitute every type parameter by its assignment in `ρ` (a closed base), structurally.  With
   `ρ` closed the result is type parameter-free, which is what makes the later `collapse` total,
   its `rigid` arm becomes dead.  The explicit list recursions keep the mutual block structural. -/
mutual
  def substBase (ρ : GEnv) : Base → Base
    | .top       => .top
    | .bot       => .bot
    | .prim p    => .prim p
    | .union a b => .union (substBase ρ a) (substBase ρ b)
    | .shape r   => .shape (substRow ρ r)
    | .rigid α   => ρ α

  def substRow (ρ : GEnv) : Row → Row
    | .simple fs u => .simple (substFields ρ fs) (substField ρ u)
    | .splat es    => .splat (substElems ρ es)

  def substFields (ρ : GEnv) : List (Label × FieldDesc) → List (Label × FieldDesc)
    | []           => []
    | (l, d) :: fs => (l, substField ρ d) :: substFields ρ fs

  def substField (ρ : GEnv) : FieldDesc → FieldDesc
    | .req b => .req (substBase ρ b)
    | .opt b => .opt (substBase ρ b)

  def substElems (ρ : GEnv) : List SplatElem → List SplatElem
    | []      => []
    | e :: es => substElem ρ e :: substElems ρ es

  def substElem (ρ : GEnv) : SplatElem → SplatElem
    | .spread b => .spread (substBase ρ b)
end

/- Collapse a rigid-free row to a single simple row by folding `mergeSimple` rightmost-wins over
   the splat.  A spread base contributes: a shape's row (recursively collapsed — a spread argument
   may itself be a splat shape); the bottom row for `.bot`; and the merge-identity `emptyRow` for
   every non-shape arm, including the `rigid` arm, which is dead on rigid-free input. -/
mutual
  def collapseRow : Row → SimpleRow
    | .simple fs u => normalize fs u
    | .splat es    => collapseSplat es

  def collapseSplat : List SplatElem → SimpleRow
    | []      => emptyRow
    | e :: es => collapseFold es (collapseElem e)

  def collapseFold : List SplatElem → SimpleRow → SimpleRow
    | [],      acc => acc
    | e :: es, acc => collapseFold es (mergeSimple acc (collapseElem e))

  def collapseElem : SplatElem → SimpleRow
    | .spread b => collapseBase b

  def collapseBase : Base → SimpleRow
    | .shape r   => collapseRow r
    | .bot       => botRow
    | .top       => emptyRow
    | .prim _    => emptyRow
    | .union _ _ => emptyRow
    | .rigid _   => emptyRow
end

/-- Evaluate a row under a ground instantiation: substitute the parameters, then collapse. -/
def evalRow (ρ : GEnv) (r : Row) : SimpleRow := collapseRow (substRow ρ r)

/-- `substFields` preserves the key list (it rewrites descriptors, never labels). -/
theorem substFields_keys (ρ : GEnv) :
    ∀ fs : List (Label × FieldDesc), (substFields ρ fs).map Prod.fst = fs.map Prod.fst
  | []           => rfl
  | (k, d) :: tl => by
    show ((k, substField ρ d) :: substFields ρ tl).map Prod.fst = ((k, d) :: tl).map Prod.fst
    rw [List.map_cons, List.map_cons, substFields_keys ρ tl]

/-- Substitute the field descriptors of a simple row.  Keys are unchanged, so `Nodup` carries. -/
def substSimple (ρ : GEnv) (s : SimpleRow) : SimpleRow where
  known   := substFields ρ s.known
  unknown := substField ρ s.unknown
  nodup   := by rw [substFields_keys]; exact s.nodup

/-- A ground instantiation is **closed** when substituting it again fixes the simple row each
    parameter collapses to — i.e. the parameters are sent to genuinely ground rows.  This is what
    makes `evalRow` ground fully, and is the consequence the bridge lemma needs. -/
def Closed (ρ : GEnv) : Prop := ∀ α, substSimple ρ (collapseBase (ρ α)) = collapseBase (ρ α)

/- ---------------------------------------------------------------------------------------------- -/
/- ## 13. Compatibility and the semantic subrow                                                   -/
/- ---------------------------------------------------------------------------------------------- -/

/-- An instantiation is compatible with a bounds environment when it is `Closed` (grounds the
    parameters fully) and respects every declared parameter's bounds.  The bounds may mention other
    parameters, so they are substituted under the same `ρ` first, putting both sides of each
    `SubBase` on the same ground footing.

    One refinement is still outstanding: that a spread-position parameter contributes a single row.
    That is *not* a ban on unions at spread position — a union there denotes a choice and is
    denotation-preservingly distributed up to the type level by `canon`
    (`Shape |…, r1|r2, …| ≡ Shape |…, r1, …| | Shape |…, r2, …|`), so by the time the subrow machinery
    runs every spread is a single shape/bottom.  It is thus expected to be *established by
    normalisation*, and will be added when a proof needs it. -/
def Compatible (ρ : GEnv) (Γ : TyParamEnv) : Prop :=
  Closed ρ ∧
  ∀ α b, Γ α = some b →
    SubBase (substBase ρ b.lower) (ρ α) ∧ SubBase (ρ α) (substBase ρ b.upper)

/-- The semantic subrow: `r` is a subrow of `p` under `Γ` when, for every compatible
    instantiation, the evaluated simple rows are pointwise related by `SubField_row`.  This is the
    ground truth the corner decision is later proved to decide. -/
def SemSubRow (r p : Row) (Γ : TyParamEnv) : Prop :=
  ∀ ρ, Compatible ρ Γ → SubField_row (evalRow ρ r) (evalRow ρ p)

/- ---------------------------------------------------------------------------------------------- -/
/- ## 14. Per-label symbolic projection                                                           -/
/- ---------------------------------------------------------------------------------------------- -/

/-- Project a simple row at an *optional* label: `none` is the unknown slot, `some l` an ordinary
    label.  Mirrors the implementation's `Label.t option` interface, where `None` stands for every
    unmentioned label (which all project to `unknown`). -/
def projOpt (r : SimpleRow) : Option Label → FieldDesc
  | none   => r.unknown
  | some l => proj r l

/- The field a *spread base* contributes at an optional label `l`, given a *field assignment* `g`
   that supplies each type parameter's field there.  This is the symbolic, per-label counterpart of
   `proj ∘ collapse`: `splatFoldAt` folds `mergeField` left-to-right over the splat (rightmost wins),
   exactly as `evalRow`'s collapse folds `mergeSimple`, so the two agree label-by-label without any
   associativity argument (the bridge lemma).  A spread of a parameter consults `g`; of the bottom
   row gives `req ⊥`; of an inline simple row projects it; of a splat shape recurses; the remaining
   non-well-formed arms give the merge-identity field `opt ⊥`. -/
mutual
  def splatFieldAt (g : Ty_param → FieldDesc) (l : Option Label) : List SplatElem → FieldDesc
    | []      => .opt .bot
    | e :: es => splatFoldAt g l es (elemFieldAt g l e)

  def splatFoldAt (g : Ty_param → FieldDesc) (l : Option Label) :
      List SplatElem → FieldDesc → FieldDesc
    | [],      acc => acc
    | e :: es, acc => splatFoldAt g l es (mergeField acc (elemFieldAt g l e))

  def elemFieldAt (g : Ty_param → FieldDesc) (l : Option Label) : SplatElem → FieldDesc
    | .spread b => baseFieldAt g l b

  def baseFieldAt (g : Ty_param → FieldDesc) (l : Option Label) : Base → FieldDesc
    | .rigid α              => g α
    | .bot                  => .req .bot
    | .shape (.simple fs u) => projOpt (normalize fs u) l
    | .shape (.splat es)    => splatFieldAt g l es
    | .top                  => .opt .bot
    | .prim _               => .opt .bot
    | .union _ _            => .opt .bot
end

/-- The field a row contributes at an optional label `l`, under a field assignment `g`.  A thin
    dispatcher over the mutual block above (it is not itself recursive). -/
def rowFieldAt (g : Ty_param → FieldDesc) (l : Option Label) : Row → FieldDesc
  | .simple fs u => projOpt (normalize fs u) l
  | .splat es    => splatFieldAt g l es

/- ---------------------------------------------------------------------------------------------- -/
/- ## 15. The per-label form                                                                      -/
/- ---------------------------------------------------------------------------------------------- -/

/-- `SemSubRow` is exactly a per-label condition: a subrow holds under `Γ` iff, for every
    compatible instantiation and every label, the evaluated rows' projections are a subfield.  This
    is just `SubField_row` unfolded pointwise; it is the form the corner reduction consumes. -/
theorem semSubRow_iff_perLabel (r p : Row) (Γ : TyParamEnv) :
    SemSubRow r p Γ ↔
      ∀ ρ, Compatible ρ Γ → ∀ l, SubField (proj (evalRow ρ r) l) (proj (evalRow ρ p) l) := by
  constructor
  · -- forward: read off each label from the `SubField_row`
    intro h ρ hc l
    exact (h ρ hc).at l
  · -- backward: repackage the pointwise family as a `SubField_row`
    intro h ρ hc
    exact .mk (h ρ hc)

/- ---------------------------------------------------------------------------------------------- -/
/- ## 16. Naturality lemmas for the bridge                                                        -/
/- ---------------------------------------------------------------------------------------------- -/

/-- `projOpt` distributes over `mergeSimple`, at an optional label.  At `none` it is the merged
    `unknown` (definitional); at `some l` it is `proj_mergeSimple`. -/
theorem projOpt_mergeSimple (a b : SimpleRow) (l : Option Label) :
    projOpt (mergeSimple a b) l = mergeField (projOpt a l) (projOpt b l) := by
  cases l with
  | none     => rfl
  | some lbl => exact proj_mergeSimple a b lbl

/-- `substField` is a homomorphism for `mergeField`.  `mergeField` only ever wraps its bases with
    the raw `union` constructor, through which `substBase` pushes definitionally, so every case is
    `rfl` once the right/left requiredness is split. -/
theorem substField_mergeField (ρ : GEnv) (x y : FieldDesc) :
    substField ρ (mergeField x y) = mergeField (substField ρ x) (substField ρ y) := by
  cases y with
  | req t => rfl
  | opt t =>
    cases x with
    | req u => rfl
    | opt u => rfl

/-- `substFields` (substitute into a field list) commutes with `lookup`. -/
theorem substFields_lookup (ρ : GEnv) (lbl : Label) :
    ∀ fs : List (Label × FieldDesc),
      (substFields ρ fs).lookup lbl = (fs.lookup lbl).map (substField ρ)
  | []          => rfl
  | (k, d) :: tl => by
    -- `substFields` of a cons is `(k, substField ρ d) :: substFields ρ tl`
    show ((k, substField ρ d) :: substFields ρ tl).lookup lbl
        = (((k, d) :: tl).lookup lbl).map (substField ρ)
    rw [List.lookup_cons, List.lookup_cons]
    -- `lookup_cons` leaves a `match lbl == k`; case on the boolean, then both sides reduce
    cases lbl == k with
    | false => exact substFields_lookup ρ lbl tl
    | true  => rfl

/-- `substField` commutes with `projOpt ∘ normalize`: substituting the fields of a normalised row,
    then projecting, equals projecting then substituting.  This is the inline-simple-row leaf of
    the bridge. -/
theorem substField_projOpt_normalize (ρ : GEnv) (fs : List (Label × FieldDesc))
    (u : FieldDesc) (l : Option Label) :
    substField ρ (projOpt (normalize fs u) l)
      = projOpt (normalize (substFields ρ fs) (substField ρ u)) l := by
  cases l with
  | none => rfl   -- both sides are `substField ρ u` (`normalize`'s unknown is its `u` argument)
  | some lbl =>
    -- reduce both projections via `proj_normalize`, push `substField` through the `lookup`
    show substField ρ (proj (normalize fs u) lbl)
        = proj (normalize (substFields ρ fs) (substField ρ u)) lbl
    rw [proj_normalize fs u lbl, proj_normalize (substFields ρ fs) (substField ρ u) lbl,
        substFields_lookup]
    cases fs.lookup lbl with
    | none   => rfl
    | some d => rfl

/- ---------------------------------------------------------------------------------------------- -/
/- ## 17. The bridge: `rowFieldAt` instantiated equals the evaluated projection                   -/
/- ---------------------------------------------------------------------------------------------- -/

/-- The field assignment a ground instantiation `ρ` induces at label `l`: each parameter is sent to
    the field its assigned row contributes there. -/
def gOf (ρ : GEnv) (l : Option Label) : Ty_param → FieldDesc :=
  fun α => projOpt (collapseBase (ρ α)) l

/- The bridge, by mutual induction over the splat structure.  Every case is discharged by the
   naturality lemmas (`substField_projOpt_normalize`, `substField_mergeField`, `projOpt_mergeSimple`)
   plus definitional unfolding; the only parameter-dependent case is `rigid`, which is exactly the
   hypothesis `hg` — that `substField ρ` fixes `gOf ρ l α` (a consequence of `ρ` being closed, to be
   discharged separately).  `splatFoldAt` carries the invariant "the field accumulator is the
   projection of the simple-row accumulator", preserved at each step by the merge naturality. -/
mutual
  theorem substField_baseFieldAt (ρ : GEnv) (l : Option Label)
      (hg : ∀ α, substField ρ (gOf ρ l α) = gOf ρ l α) :
      ∀ b : Base,
        substField ρ (baseFieldAt (gOf ρ l) l b) = projOpt (collapseBase (substBase ρ b)) l
    | .rigid α              => by show substField ρ (gOf ρ l α) = gOf ρ l α; exact hg α
    | .bot                  => by cases l <;> rfl
    | .top                  => by cases l <;> rfl
    | .prim _               => by cases l <;> rfl
    | .union _ _            => by cases l <;> rfl
    | .shape (.simple fs u) => substField_projOpt_normalize ρ fs u l
    | .shape (.splat es)    => substField_splatFieldAt ρ l hg es

  theorem substField_elemFieldAt (ρ : GEnv) (l : Option Label)
      (hg : ∀ α, substField ρ (gOf ρ l α) = gOf ρ l α) :
      ∀ e : SplatElem,
        substField ρ (elemFieldAt (gOf ρ l) l e) = projOpt (collapseElem (substElem ρ e)) l
    | .spread b => substField_baseFieldAt ρ l hg b

  theorem substField_splatFieldAt (ρ : GEnv) (l : Option Label)
      (hg : ∀ α, substField ρ (gOf ρ l α) = gOf ρ l α) :
      ∀ es : List SplatElem,
        substField ρ (splatFieldAt (gOf ρ l) l es) = projOpt (collapseSplat (substElems ρ es)) l
    | []      => by cases l <;> rfl
    | e :: es =>
        substField_splatFoldAt ρ l hg es (elemFieldAt (gOf ρ l) l e)
          (collapseElem (substElem ρ e)) (substField_elemFieldAt ρ l hg e)

  theorem substField_splatFoldAt (ρ : GEnv) (l : Option Label)
      (hg : ∀ α, substField ρ (gOf ρ l α) = gOf ρ l α) :
      ∀ (es : List SplatElem) (acc : FieldDesc) (accS : SimpleRow),
        substField ρ acc = projOpt accS l →
        substField ρ (splatFoldAt (gOf ρ l) l es acc)
          = projOpt (collapseFold (substElems ρ es) accS) l
    | [],      _,   _,    hinv => hinv
    | e :: es, acc, accS, hinv =>
        substField_splatFoldAt ρ l hg es (mergeField acc (elemFieldAt (gOf ρ l) l e))
          (mergeSimple accS (collapseElem (substElem ρ e)))
          (by rw [substField_mergeField, hinv, substField_elemFieldAt ρ l hg e, projOpt_mergeSimple])
end

/-- **The bridge.**  Under the closedness hypothesis `hg`, the symbolic per-label projection of `r`
    (with parameters resolved by `gOf ρ l`), then ground by `substField ρ`, equals the projection of
    the evaluated row.  This connects the corner-enumeration object `rowFieldAt` to the semantic
    `evalRow`. -/
theorem rowFieldAt_eval (ρ : GEnv) (l : Option Label)
    (hg : ∀ α, substField ρ (gOf ρ l α) = gOf ρ l α) :
    ∀ r : Row, substField ρ (rowFieldAt (gOf ρ l) l r) = projOpt (evalRow ρ r) l
  | .simple fs u => substField_projOpt_normalize ρ fs u l
  | .splat es    => substField_splatFieldAt ρ l hg es

/-- `substField` commutes with `projOpt`: substituting then projecting equals projecting the
    substituted row. -/
theorem projOpt_substSimple (ρ : GEnv) (s : SimpleRow) (l : Option Label) :
    substField ρ (projOpt s l) = projOpt (substSimple ρ s) l := by
  cases l with
  | none => rfl
  | some lbl =>
    simp only [projOpt, proj, substSimple, substFields_lookup]
    cases s.known.lookup lbl with
    | none   => rfl
    | some d => rfl

/-- Closedness discharges the bridge's hypothesis: a closed instantiation fixes the field each
    parameter contributes.  By `projOpt_substSimple`, substituting the projection equals projecting
    the substituted row, which `Closed` leaves unchanged. -/
theorem gOf_fixed_of_closed (ρ : GEnv) (l : Option Label) (h : Closed ρ) :
    ∀ α, substField ρ (gOf ρ l α) = gOf ρ l α := by
  intro α
  show substField ρ (projOpt (collapseBase (ρ α)) l) = projOpt (collapseBase (ρ α)) l
  rw [projOpt_substSimple, h α]

/-- **The bridge, for a compatible instantiation** — closedness supplied by `Compatible`. -/
theorem rowFieldAt_eval_compatible (ρ : GEnv) (Γ : TyParamEnv) (hc : Compatible ρ Γ)
    (l : Option Label) (r : Row) :
    substField ρ (rowFieldAt (gOf ρ l) l r) = projOpt (evalRow ρ r) l :=
  rowFieldAt_eval ρ l (gOf_fixed_of_closed ρ l hc.1) r

end Splat
