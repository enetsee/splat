import Splat.Subtyping

/-!
# Step-indexed denotational model and soundness

`Val`, `denTy`/`denField`/`denRow`, and `denTy_sound` (`SubTy t u ⟹ ⟦t⟧ ⊆ ⟦u⟧`).
-/

namespace Splat

/- ## 9. Runtime values and step-indexed denotation                  -/
/- ------------------------------------------------------------------ -/

inductive Val where
  | nat    : Nat → Val
  | bool   : Bool → Val
  | record : List (Label × Val) → Val

/-- Whether a runtime field-slot satisfies a descriptor, given a type-denotation `P`.
    Shared by `denTy`'s shape case, `denField`, and `denRow` so they agree definitionally. -/
def fieldHolds (P : Ty → Val → Prop) : FieldDesc → Option Val → Prop
  | .req t, some v => P t v
  | .req _, none   => False
  | .opt t, some v => P t v
  | .opt _, none   => True

/-- Step-indexed denotation of a type.  Fuel decrements **only** at `shape` (the sole place
    recursion leaves the structural subterms, by pulling a row out of `ρ`); `union` recurses
    at the *same* fuel since its components are structural subterms.  This is exactly what
    makes finite-index soundness of `union` hold.  Termination is lexicographic on
    `(fuel, sizeOf t)`. -/
def denTy : Nat → GEnv → Ty → Val → Prop
  | 0,     _, _,          _          => False
  | _+1,   _, .top,       _          => True
  | _+1,   _, .bot,       _          => False
  | _+1,   _, .nat,       .nat _     => True
  | _+1,   _, .nat,       _          => False
  | _+1,   _, .bool,      .bool _    => True
  | _+1,   _, .bool,      _          => False
  | n+1,   ρ, .union a b, v          => denTy (n+1) ρ a v ∨ denTy (n+1) ρ b v
  | n+1,   ρ, .shape r,   .record fs =>
      ∀ l, fieldHolds (fun t v => denTy n ρ t v) (proj (evalRow ρ r) l) (fs.lookup l)
  | _+1,   _, .shape _,   .nat _     => False
  | _+1,   _, .shape _,   .bool _    => False
termination_by fuel _ t _ => (fuel, sizeOf t)
decreasing_by all_goals simp_wf; all_goals omega

/-- Denotation of a field descriptor against an optional runtime slot. -/
def denField (n : Nat) (ρ : GEnv) (d : FieldDesc) (ov : Option Val) : Prop :=
  fieldHolds (fun t v => denTy n ρ t v) d ov

/-- Denotation of a simple row against a runtime record. -/
def denRow (n : Nat) (ρ : GEnv) (r : SimpleRow) (fs : List (Label × Val)) : Prop :=
  ∀ l, denField n ρ (proj r l) (fs.lookup l)

/-- The "true" denotations are the limits over all fuel. -/
def denTyLim    (ρ : GEnv) (t : Ty)        (v : Val)                    : Prop := ∀ n, denTy   n ρ t v
def denFieldLim (ρ : GEnv) (d : FieldDesc) (ov : Option Val)           : Prop := ∀ n, denField n ρ d ov
def denRowLim   (ρ : GEnv) (r : SimpleRow) (fs : List (Label × Val))   : Prop := ∀ n, denRow   n ρ r fs

/-- Bridge: a `shape` of a simple row denotes exactly as `denRow` at one less fuel.
    Holds definitionally thanks to the shared `fieldHolds` and `proj_normalize_simplerow`. -/
theorem denTy_shape (ρ : GEnv) (m : Nat) (r : SimpleRow) (fs : List (Label × Val)) :
    denTy (m+1) ρ (.shape (.simple r.fields r.unknown)) (.record fs) = denRow m ρ r fs := by
  simp only [denTy, denRow, denField, evalRow, proj_normalize_simplerow]

/- ------------------------------------------------------------------ -/
/- ## 10. Soundness of SubTy / SubField / SubField_row               -/
/- ------------------------------------------------------------------ -/

/-- Field soundness at a fixed fuel, given type soundness at that fuel. -/
theorem denField_sound (ρ : GEnv) (n : Nat)
    (ihT : ∀ {t u}, SubTy t u → ∀ v, denTy n ρ t v → denTy n ρ u v)
    {d e : FieldDesc} (h : SubField d e) (ov : Option Val) (hov : denField n ρ d ov) :
    denField n ρ e ov := by
  cases h with
  | req_req t u ht => cases ov with | some v => exact ihT ht v hov | none => exact hov
  | opt_opt t u ht => cases ov with | some v => exact ihT ht v hov | none => exact hov
  | req_opt t u ht => cases ov with | some v => exact ihT ht v hov | none => exact False.elim hov

/-- Row soundness at a fixed fuel, given type soundness at that fuel. -/
theorem denRow_sound (ρ : GEnv) (n : Nat)
    (ihT : ∀ {t u}, SubTy t u → ∀ v, denTy n ρ t v → denTy n ρ u v)
    {r p : SimpleRow} (h : SubField_row r p) (fs : List (Label × Val))
    (hfs : denRow n ρ r fs) : denRow n ρ p fs :=
  fun l => denField_sound ρ n ihT (h.at l) (fs.lookup l) (hfs l)

/-- **Type soundness, step-indexed.**  Proved by induction on fuel; the derivation is
    consumed by the mutual recursor `SubTy.rec` (the three motives give soundness of types,
    fields, and rows at the current fuel).  Only `shape_sub` drops a fuel level, where it
    appeals to `denRow_sound` at the lower level via the fuel IH. -/
theorem denTy_sound (ρ : GEnv) :
    ∀ n {a b : Ty}, SubTy a b → ∀ v, denTy n ρ a v → denTy n ρ b v := by
  intro n
  induction n with
  | zero => intro a b _ v hv; simp only [denTy] at hv
  | succ m ih =>
    intro a b h
    refine SubTy.rec
      (motive_1 := fun a b _ => ∀ v, denTy (m+1) ρ a v → denTy (m+1) ρ b v)
      (motive_2 := fun d e _ => ∀ ov, denField (m+1) ρ d ov → denField (m+1) ρ e ov)
      (motive_3 := fun r p _ => ∀ fs, denRow (m+1) ρ r fs → denRow (m+1) ρ p fs)
      ?refl ?top ?bot ?ul ?ur ?uc ?us ?tr ?ss ?rr ?oo ?ro ?mk h
    case refl => intro t v hv; exact hv
    case top => intro t v _; simp only [denTy]
    case bot => intro t v hv; simp only [denTy] at hv
    case ul => intro t u v hv; simp only [denTy]; exact Or.inl hv
    case ur => intro t u v hv; simp only [denTy]; exact Or.inr hv
    case uc => intro t u v hv; simp only [denTy] at hv ⊢; exact Or.symm hv
    case us =>
      intro t u w _ _ ih1 ih2 v hv
      simp only [denTy] at hv
      rcases hv with hv | hv
      · exact ih1 v hv
      · exact ih2 v hv
    case tr => intro t u w _ _ ih1 ih2 v hv; exact ih2 v (ih1 v hv)
    case ss =>
      intro r p hrow _ih3 v hv
      cases v with
      | record fs =>
          rw [denTy_shape] at hv ⊢
          exact denRow_sound ρ m (fun ht v => ih ht v) hrow fs hv
      | nat k => simp only [denTy] at hv
      | bool b => simp only [denTy] at hv
    case rr =>
      intro t u _ ih1 ov hov
      cases ov with | some v => exact ih1 v hov | none => exact hov
    case oo =>
      intro t u _ ih1 ov hov
      cases ov with | some v => exact ih1 v hov | none => exact hov
    case ro =>
      intro t u _ ih1 ov hov
      cases ov with | some v => exact ih1 v hov | none => exact False.elim hov
    case mk =>
      intro r p _ ih2 fs hfs l
      exact ih2 l (fs.lookup l) (hfs l)

/-- Field soundness, step-indexed (corollary). -/
theorem denField_sound' {d e : FieldDesc} (h : SubField d e) (ρ : GEnv) (n : Nat) :
    ∀ ov, denField n ρ d ov → denField n ρ e ov :=
  denField_sound ρ n (fun ht v => denTy_sound ρ n ht v) h

/-- Row soundness, step-indexed (corollary). -/
theorem denRow_sound' {r p : SimpleRow} (h : SubField_row r p) (ρ : GEnv) (n : Nat) :
    ∀ fs, denRow n ρ r fs → denRow n ρ p fs :=
  denRow_sound ρ n (fun ht v => denTy_sound ρ n ht v) h

-- Limit versions follow immediately.
theorem denTyLim_sound {t u : Ty} (h : SubTy t u) (ρ : GEnv) :
    ∀ v, denTyLim ρ t v → denTyLim ρ u v :=
  fun v hv n => denTy_sound ρ n h v (hv n)

theorem denFieldLim_sound {d e : FieldDesc} (h : SubField d e) (ρ : GEnv) :
    ∀ ov, denFieldLim ρ d ov → denFieldLim ρ e ov :=
  fun ov hov n => denField_sound' h ρ n ov (hov n)

theorem denRowLim_sound {r p : SimpleRow} (h : SubField_row r p) (ρ : GEnv) :
    ∀ fs, denRowLim ρ r fs → denRowLim ρ p fs :=
  fun fs hf n => denRow_sound' h ρ n fs (hf n)

end Splat
