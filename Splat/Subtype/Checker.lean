import Splat.Subtyping

/-!
# The fuel-indexed subtype checker `decSubTy`

`DecidableEq Ty`, `decField`/`decRowFields`, `decSubTy` (eq-check + body), and its
soundness and fuel monotonicity.
-/

namespace Splat

/-! ## Stage 2c — a fuel-indexed subtype checker `decSubTy`, proved SOUND

`decSubTy n t u` is a syntax-directed checker, fuel `n` for termination (decremented
at every step).  The `shape` case checks the labels are duplicate-free (so the two
shapes really are `SimpleRow`s and `shape_sub` applies) and then recurses through the
fields.  Everything unrecognised (incl. `shape`-of-spread, and running out of fuel)
returns `false` — so the checker is **sound but not yet complete**; completeness needs
reflexivity+transitivity admissibility (next). -/

/-! ### `DecidableEq Ty` (hand-written — Lean won't derive it for this nested mutual
inductive).  Needed so the decision procedure can recognise reflexivity of the
degenerate `shape` types (`shape`-of-spread, `shape`-of-non-nodup) that `SubTy.refl`
makes self-subtypes but the syntax-directed checker can't otherwise see. -/

mutual
def decEqTy : (a b : Ty) → Decidable (a = b)
  | .top, .top => isTrue rfl
  | .bot, .bot => isTrue rfl
  | .nat, .nat => isTrue rfl
  | .bool, .bool => isTrue rfl
  | .union a b, .union c d =>
    match decEqTy a c, decEqTy b d with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; injection h with e1 e2; exact h1 e1)
    | _, isFalse h2 => isFalse (by intro h; injection h with e1 e2; exact h2 e2)
  | .shape r, .shape s =>
    match decEqRow r s with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; injection he with e; exact h e)
  | .top, .bot | .top, .nat | .top, .bool | .top, .union _ _ | .top, .shape _
  | .bot, .top | .bot, .nat | .bot, .bool | .bot, .union _ _ | .bot, .shape _
  | .nat, .top | .nat, .bot | .nat, .bool | .nat, .union _ _ | .nat, .shape _
  | .bool, .top | .bool, .bot | .bool, .nat | .bool, .union _ _ | .bool, .shape _
  | .union _ _, .top | .union _ _, .bot | .union _ _, .nat | .union _ _, .bool | .union _ _, .shape _
  | .shape _, .top | .shape _, .bot | .shape _, .nat | .shape _, .bool | .shape _, .union _ _ =>
    isFalse (fun h => nomatch h)
def decEqFD : (a b : FieldDesc) → Decidable (a = b)
  | .req a, .req b =>
    match decEqTy a b with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; injection he with e; exact h e)
  | .opt a, .opt b =>
    match decEqTy a b with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; injection he with e; exact h e)
  | .req _, .opt _ | .opt _, .req _ => isFalse (fun h => nomatch h)
def decEqLF : (xs ys : List (Label × FieldDesc)) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (fun h => nomatch h)
  | (l1, d1) :: t1, (l2, d2) :: t2 =>
    match (inferInstance : Decidable (l1 = l2)), decEqFD d1 d2, decEqLF t1 t2 with
    | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1; subst h2; subst h3; rfl)
    | isFalse h1, _, _ => isFalse (by intro h; injection h with e _; exact h1 (congrArg Prod.fst e))
    | _, isFalse h2, _ => isFalse (by intro h; injection h with e _; exact h2 (congrArg Prod.snd e))
    | _, _, isFalse h3 => isFalse (by intro h; injection h with _ e; exact h3 e)
def decEqLS : (xs ys : List SpreadElem) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (fun h => nomatch h)
  | x :: t1, y :: t2 =>
    match decEqSE x y, decEqLS t1 t2 with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; injection h with e _; exact h1 e)
    | _, isFalse h2 => isFalse (by intro h; injection h with _ e; exact h2 e)
def decEqRow : (a b : Row) → Decidable (a = b)
  | .simple f1 u1, .simple f2 u2 =>
    match decEqLF f1 f2, decEqTy u1 u2 with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; injection h with e1 e2; exact h1 e1)
    | _, isFalse h2 => isFalse (by intro h; injection h with e1 e2; exact h2 e2)
  | .spread s1, .spread s2 =>
    match decEqLS s1 s2 with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; injection he with e; exact h e)
  | .simple _ _, .spread _ | .spread _, .simple _ _ => isFalse (fun h => nomatch h)
def decEqSE : (a b : SpreadElem) → Decidable (a = b)
  | .simpleElem f1 u1, .simpleElem f2 u2 =>
    match decEqLF f1 f2, decEqTy u1 u2 with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; injection h with e1 e2; exact h1 e1)
    | _, isFalse h2 => isFalse (by intro h; injection h with e1 e2; exact h2 e2)
  | .rowparam s1, .rowparam s2 =>
    match (inferInstance : Decidable (s1 = s2)) with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro he; injection he with e; exact h e)
  | .simpleElem _ _, .rowparam _ | .rowparam _, .simpleElem _ _ => isFalse (fun h => nomatch h)
end

instance : DecidableEq Ty := decEqTy

def FieldDesc.ty : FieldDesc → Ty
  | .req t => t
  | .opt t => t

/-- Raw projection on a field list + unknown bound (matches `proj` on the
    corresponding `SimpleRow`, definitionally). -/
def projRaw (fs : List (Label × FieldDesc)) (u : Ty) (l : Label) : FieldDesc :=
  (fs.lookup l).getD (.opt u)

/-- `proj` on a `SimpleRow` built from raw data is exactly `projRaw`. -/
theorem proj_mk (fs : List (Label × FieldDesc)) (fu : Ty)
    (hf : (fs.map Prod.fst).Nodup) (l : Label) :
    proj ⟨fs, fu, hf⟩ l = projRaw fs fu l := by
  simp only [proj, projRaw]; cases fs.lookup l <;> rfl

theorem proj_eq_projRaw (r : SimpleRow) (l : Label) :
    proj r l = projRaw r.fields r.unknown l :=
  proj_mk r.fields r.unknown r.nodup l

/-- Field-level check, parameterised by a type-level checker. -/
def decField (sub : Ty → Ty → Bool) : FieldDesc → FieldDesc → Bool
  | .opt _, .req _ => false
  | d, e => sub d.ty e.ty

/-- Row-level check on raw field lists (finite labels + the `unknown` bound). -/
def decRowFields (sub : Ty → Ty → Bool)
    (fs : List (Label × FieldDesc)) (fu : Ty) (gs : List (Label × FieldDesc)) (gu : Ty) : Bool :=
  ((fs.map Prod.fst ++ gs.map Prod.fst).all
     (fun l => decField sub (projRaw fs fu l) (projRaw gs gu l)))
  && decField sub (.opt fu) (.opt gu)

-- Matching `t` first (then `u`) keeps the recursion structural and makes the match
-- reduce under `cases t`/`cases u` (an overlapping `match t, u` blocks `simp` when `u`
-- is still a variable).
/-- The syntax-directed body of `decSubTy` (one unfolding step), parameterised by
    the recursive checker `rec`. -/
def decSubTyBody (rec : Ty → Ty → Bool) : Ty → Ty → Bool
  | .bot, _ => true
  | .union a b, u => rec a u && rec b u
  | .top, u =>
    match u with
    | .top => true
    | .union a b => rec .top a || rec .top b
    | _ => false
  | .nat, u =>
    match u with
    | .nat => true
    | .top => true
    | .union a b => rec .nat a || rec .nat b
    | _ => false
  | .bool, u =>
    match u with
    | .bool => true
    | .top => true
    | .union a b => rec .bool a || rec .bool b
    | _ => false
  | .shape r, u =>
    match u with
    | .top => true
    | .union a b => rec (.shape r) a || rec (.shape r) b
    | .shape s =>
      match r, s with
      | .simple fs fu, .simple gs gu =>
        decide ((fs.map Prod.fst).Nodup) && decide ((gs.map Prod.fst).Nodup)
          && decRowFields rec fs fu gs gu
      | _, _ => false
    | _ => false

/-- The fuel-indexed checker: a leading syntactic-equality check (so reflexivity is
    recognised at *every* position, including spread-shapes and duplicate-label
    shapes, which the body deliberately ignores) followed by one body step. -/
def decSubTy : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n+1, t, u => if t = u then true else decSubTyBody (decSubTy n) t u

/-- Unfolding `decSubTy` at successor fuel. -/
theorem decSubTy_succ (n : Nat) (t u : Ty) :
    decSubTy (n+1) t u = if t = u then true else decSubTyBody (decSubTy n) t u := rfl

/-- Build a `decSubTy` success from a body success (the equality branch only ever
    *adds* successes). -/
theorem decSubTy_of_body {n t u} (h : decSubTyBody (decSubTy n) t u = true) :
    decSubTy (n+1) t u = true := by
  rw [decSubTy_succ]; by_cases he : t = u
  · rw [if_pos he]
  · rw [if_neg he]; exact h

/-- Invert a `decSubTy` success: either the two types are equal, or the body succeeds. -/
theorem decSubTy_succ_inv {n t u} (h : decSubTy (n+1) t u = true) :
    t = u ∨ decSubTyBody (decSubTy n) t u = true := by
  rw [decSubTy_succ] at h; by_cases he : t = u
  · exact Or.inl he
  · rw [if_neg he] at h; exact Or.inr h

/-- Reflexivity is recognised at any positive fuel (the leading equality check). -/
theorem decSubTy_refl (n : Nat) (t : Ty) : decSubTy (n+1) t t = true := by
  rw [decSubTy_succ, if_pos rfl]

/-- `decField` is sound, given a sound type-checker. -/
theorem decField_sound {sub : Ty → Ty → Bool} (hsub : ∀ t u, sub t u = true → SubTy t u) :
    ∀ d e, decField sub d e = true → SubField d e := by
  intro d e h
  cases d with
  | req t =>
    cases e with
    | req u => exact SubField.req_req t u (hsub t u (by simpa [decField, FieldDesc.ty] using h))
    | opt u => exact SubField.req_opt t u (hsub t u (by simpa [decField, FieldDesc.ty] using h))
  | opt t =>
    cases e with
    | req u => simp [decField] at h
    | opt u => exact SubField.opt_opt t u (hsub t u (by simpa [decField, FieldDesc.ty] using h))

/-- `decRowFields` is sound (on nodup field lists), given a sound type-checker. -/
theorem decRowFields_sound {sub : Ty → Ty → Bool} (hsub : ∀ t u, sub t u = true → SubTy t u)
    (fs : List (Label × FieldDesc)) (fu : Ty) (gs : List (Label × FieldDesc)) (gu : Ty)
    (hf : (fs.map Prod.fst).Nodup) (hg : (gs.map Prod.fst).Nodup)
    (h : decRowFields sub fs fu gs gu = true) :
    SubField_row ⟨fs, fu, hf⟩ ⟨gs, gu, hg⟩ := by
  rw [decRowFields, Bool.and_eq_true] at h
  obtain ⟨hall, hunk⟩ := h
  refine (subField_row_iff ⟨fs, fu, hf⟩ ⟨gs, gu, hg⟩).mpr ⟨?_, ?_⟩
  · intro l hl
    change l ∈ fs.map Prod.fst ++ gs.map Prod.fst at hl
    rw [proj_mk, proj_mk]
    exact decField_sound hsub _ _ ((List.all_eq_true.mp hall) l hl)
  · exact decField_sound hsub _ _ hunk

/-- `decField` is monotone in its type-checker argument. -/
theorem decField_mono {sub sub' : Ty → Ty → Bool} (hm : ∀ t u, sub t u = true → sub' t u = true)
    (d e : FieldDesc) (h : decField sub d e = true) : decField sub' d e = true := by
  cases d with
  | req t =>
    cases e with
    | req u => simp only [decField, FieldDesc.ty] at h ⊢; exact hm t u h
    | opt u => simp only [decField, FieldDesc.ty] at h ⊢; exact hm t u h
  | opt t =>
    cases e with
    | req u => simp [decField] at h
    | opt u => simp only [decField, FieldDesc.ty] at h ⊢; exact hm t u h

/-- `decRowFields` is monotone in its type-checker argument. -/
theorem decRowFields_mono {sub sub' : Ty → Ty → Bool}
    (hm : ∀ t u, sub t u = true → sub' t u = true)
    (fs : List (Label × FieldDesc)) (fu : Ty) (gs : List (Label × FieldDesc)) (gu : Ty)
    (h : decRowFields sub fs fu gs gu = true) : decRowFields sub' fs fu gs gu = true := by
  simp only [decRowFields, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨fun l hl => decField_mono hm _ _ (h.1 l hl), decField_mono hm _ _ h.2⟩

/-- **Fuel monotonicity:** more fuel preserves a `true` result. -/
theorem decSubTy_mono : ∀ n t u, decSubTy n t u = true → decSubTy (n + 1) t u = true := by
  intro n
  induction n with
  | zero => intro t u h; simp [decSubTy] at h
  | succ n ih =>
    intro t u h
    rcases decSubTy_succ_inv h with rfl | h
    · exact decSubTy_refl _ _
    · apply decSubTy_of_body
      cases t with
      | bot => rfl
      | union a b =>
        simp only [decSubTyBody, Bool.and_eq_true] at h ⊢
        exact ⟨ih a u h.1, ih b u h.2⟩
      | top =>
        cases u with
        | top => rfl
        | union a b => simp only [decSubTyBody, Bool.or_eq_true] at h ⊢; exact h.imp (ih .top a) (ih .top b)
        | bot => simp [decSubTyBody] at h
        | nat => simp [decSubTyBody] at h
        | bool => simp [decSubTyBody] at h
        | shape r => simp [decSubTyBody] at h
      | nat =>
        cases u with
        | nat => rfl
        | top => rfl
        | union a b => simp only [decSubTyBody, Bool.or_eq_true] at h ⊢; exact h.imp (ih .nat a) (ih .nat b)
        | bot => simp [decSubTyBody] at h
        | bool => simp [decSubTyBody] at h
        | shape r => simp [decSubTyBody] at h
      | bool =>
        cases u with
        | bool => rfl
        | top => rfl
        | union a b => simp only [decSubTyBody, Bool.or_eq_true] at h ⊢; exact h.imp (ih .bool a) (ih .bool b)
        | bot => simp [decSubTyBody] at h
        | nat => simp [decSubTyBody] at h
        | shape r => simp [decSubTyBody] at h
      | shape r =>
        cases u with
        | top => rfl
        | union a b =>
          simp only [decSubTyBody, Bool.or_eq_true] at h ⊢
          exact h.imp (ih (.shape r) a) (ih (.shape r) b)
        | shape s =>
          cases r with
          | simple fs fu =>
            cases s with
            | simple gs gu =>
              simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
              obtain ⟨⟨hnf, hng⟩, hrow⟩ := h
              exact ⟨⟨hnf, hng⟩, decRowFields_mono ih fs fu gs gu hrow⟩
            | spread _ => simp [decSubTyBody] at h
          | spread _ => simp [decSubTyBody] at h
        | bot => simp [decSubTyBody] at h
        | nat => simp [decSubTyBody] at h
        | bool => simp [decSubTyBody] at h

/-- **`decSubTy` is sound:** if it returns `true`, the declarative `SubTy` holds. -/
theorem decSubTy_sound : ∀ n t u, decSubTy n t u = true → SubTy t u := by
  intro n
  induction n with
  | zero => intro t u h; simp [decSubTy] at h
  | succ n ih =>
    intro t u h
    rcases decSubTy_succ_inv h with rfl | h
    · exact SubTy.refl _
    · cases t with
      | bot => exact SubTy.bot u
      | union a b =>
        simp only [decSubTyBody, Bool.and_eq_true] at h
        exact SubTy.union_sub a b u (ih a u h.1) (ih b u h.2)
      | top =>
        cases u with
        | top => exact SubTy.refl _
        | union a b =>
          simp only [decSubTyBody, Bool.or_eq_true] at h
          rcases h with h | h
          · exact SubTy.trans .top a _ (ih .top a h) (SubTy.union_left a b)
          · exact SubTy.trans .top b _ (ih .top b h) (SubTy.union_right a b)
        | bot => simp [decSubTyBody] at h
        | nat => simp [decSubTyBody] at h
        | bool => simp [decSubTyBody] at h
        | shape r => simp [decSubTyBody] at h
      | nat =>
        cases u with
        | nat => exact SubTy.refl _
        | top => exact SubTy.top _
        | union a b =>
          simp only [decSubTyBody, Bool.or_eq_true] at h
          rcases h with h | h
          · exact SubTy.trans .nat a _ (ih .nat a h) (SubTy.union_left a b)
          · exact SubTy.trans .nat b _ (ih .nat b h) (SubTy.union_right a b)
        | bot => simp [decSubTyBody] at h
        | bool => simp [decSubTyBody] at h
        | shape r => simp [decSubTyBody] at h
      | bool =>
        cases u with
        | bool => exact SubTy.refl _
        | top => exact SubTy.top _
        | union a b =>
          simp only [decSubTyBody, Bool.or_eq_true] at h
          rcases h with h | h
          · exact SubTy.trans .bool a _ (ih .bool a h) (SubTy.union_left a b)
          · exact SubTy.trans .bool b _ (ih .bool b h) (SubTy.union_right a b)
        | bot => simp [decSubTyBody] at h
        | nat => simp [decSubTyBody] at h
        | shape r => simp [decSubTyBody] at h
      | shape r =>
        cases u with
        | top => exact SubTy.top _
        | union a b =>
          simp only [decSubTyBody, Bool.or_eq_true] at h
          rcases h with h | h
          · exact SubTy.trans (.shape r) a _ (ih (.shape r) a h) (SubTy.union_left a b)
          · exact SubTy.trans (.shape r) b _ (ih (.shape r) b h) (SubTy.union_right a b)
        | shape s =>
          cases r with
          | simple fs fu =>
            cases s with
            | simple gs gu =>
              simp only [decSubTyBody, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨hnf, hng⟩, hrow⟩ := h
              exact SubTy.shape_sub ⟨fs, fu, hnf⟩ ⟨gs, gu, hng⟩
                (decRowFields_sound ih fs fu gs gu hnf hng hrow)
            | spread _ => simp [decSubTyBody] at h
          | spread _ => simp [decSubTyBody] at h
        | bot => simp [decSubTyBody] at h
        | nat => simp [decSubTyBody] at h
        | bool => simp [decSubTyBody] at h


end Splat
