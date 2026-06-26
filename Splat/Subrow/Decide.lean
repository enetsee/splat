import Splat.Subrow.Complete

/-!
# Toward decidability: the in-box corner enumeration

Decidability of `SubField` (given `Decidable SubBase`, the deferred F-sub decider), and the per-label
corner machinery: `rigidCorners`, the ≤4 in-box `{req,opt}×{lo,hi}` corners of a parameter's field
box, with the membership lemmas that connect a `setBase`-corner to it.  These feed the finite corner
enumeration that makes the box-corner check decidable.
-/

namespace Splat

/- ---------------------------------------------------------------------------------------------- -/
/- ## 36. Decidability of `SubField`, and the in-box corners of a box                              -/
/- ---------------------------------------------------------------------------------------------- -/

variable [∀ a b : Base, Decidable (SubBase a b)]

/-- `SubField` is decidable as soon as `SubBase` is: case on the two requirednesses (the `opt`/`req`
    pairing is uninhabited; the other three carry a `SubBase`). -/
instance instDecidableSubField : ∀ d e : FieldDesc, Decidable (SubField d e)
  | .req t, .req u =>
    decidable_of_iff (SubBase t u) ⟨SubField.req_req, fun h => by cases h; assumption⟩
  | .req t, .opt u =>
    decidable_of_iff (SubBase t u) ⟨SubField.req_opt, fun h => by cases h; assumption⟩
  | .opt t, .opt u =>
    decidable_of_iff (SubBase t u) ⟨SubField.opt_opt, fun h => by cases h; assumption⟩
  | .opt _, .req _ => isFalse (fun h => by cases h)

omit [∀ a b : Base, Decidable (SubBase a b)] in
/-- A field whose requiredness is `d`'s and whose base lies between `lo`'s and `hi`'s bases is in the
    box `[lo, hi]`. -/
theorem setBase_in_box {lo hi d : FieldDesc} (h1 : SubField lo d) (h2 : SubField d hi) {t : Base}
    (ht1 : SubBase lo.base t) (ht2 : SubBase t hi.base) :
    SubField lo (d.setBase t) ∧ SubField (d.setBase t) hi := by
  cases d with
  | req dt =>
    -- `d.setBase t = .req t`; `h1`/`h2` force `lo = .req _` and `hi = .req _`/`.opt _`
    cases h1 with
    | req_req _ =>
      cases h2 with
      | req_req _ => exact ⟨SubField.req_req ht1, SubField.req_req ht2⟩
      | req_opt _ => exact ⟨SubField.req_req ht1, SubField.req_opt ht2⟩
  | opt dt =>
    -- `d.setBase t = .opt t`; `h2` forces `hi = .opt _`, `h1` allows `lo = .opt _`/`.req _`
    cases h2 with
    | opt_opt _ =>
      cases h1 with
      | opt_opt _ => exact ⟨SubField.opt_opt ht1, SubField.opt_opt ht2⟩
      | req_opt _ => exact ⟨SubField.req_opt ht1, SubField.opt_opt ht2⟩

/-- The in-box corners of a field box `[lo, hi]`: the four `{req,opt} × {lo.base, hi.base}` candidates
    kept only when actually inside the box (degenerate boxes give fewer). -/
def rigidCorners (lo hi : FieldDesc) : List FieldDesc :=
  [FieldDesc.req lo.base, .opt lo.base, .req hi.base, .opt hi.base].filter
    (fun d => decide (SubField lo d ∧ SubField d hi))

/-- A corner is in the box. -/
theorem mem_rigidCorners {lo hi d : FieldDesc} (h : d ∈ rigidCorners lo hi) :
    SubField lo d ∧ SubField d hi := by
  rw [rigidCorners, List.mem_filter] at h
  exact of_decide_eq_true h.2

/-- The `lo`-base corner of an in-box field is one of the box's corners. -/
theorem mem_rigidCorners_lo {lo hi d : FieldDesc} (h1 : SubField lo d) (h2 : SubField d hi) :
    d.setBase lo.base ∈ rigidCorners lo hi := by
  rw [rigidCorners, List.mem_filter]
  refine ⟨?_, decide_eq_true (setBase_in_box h1 h2 SubBase.refl
    (subField_base (subField_trans h1 h2)))⟩
  rcases FieldDesc.setBase_cases d lo.base with h | h <;> rw [h] <;> simp

/-- The `hi`-base corner of an in-box field is one of the box's corners. -/
theorem mem_rigidCorners_hi {lo hi d : FieldDesc} (h1 : SubField lo d) (h2 : SubField d hi) :
    d.setBase hi.base ∈ rigidCorners lo hi := by
  rw [rigidCorners, List.mem_filter]
  refine ⟨?_, decide_eq_true (setBase_in_box h1 h2
    (subField_base (subField_trans h1 h2)) SubBase.refl)⟩
  rcases FieldDesc.setBase_cases d hi.base with h | h <;> rw [h] <;> simp

end Splat
