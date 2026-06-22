import Splat.Poly.Syntax
import Splat.Subtyping

/-!
# Polymorphic layer: declarative subtyping (F-sub style)

`PSubTy Γ s t` — `s` is a subtype of `t` under the context `Γ`, which assigns each row
variable (atom) its interval bounds.  Function types are contravariant in the argument and
covariant in the result; bounded quantifiers (`all`) follow the F-sub kernel rule — the
subtype quantifies over a *wider* interval, and the body is compared under the (narrower)
bound, with the variable opened to a fresh atom (cofinite quantification).

The shape and bound comparisons defer to a poly-row subtyping `PSubRow`.  This first pass
gives `PSubRow` reflexivity, transitivity, and the variable interval bounds; the richer
width/depth/spread content (the Layer-1 subrow, lifted) is future work.
-/

namespace Splat.Poly

/-- A subtyping context: each row variable (atom) paired with its interval bounds. -/
abbrev Context := List (ℕ × List PSpread × List PSpread)

/-- Poly-row subtyping under a context (declarative). -/
inductive PSubRow : Context → List PSpread → List PSpread → Prop
  | refl (Γ r) : PSubRow Γ r r
  | trans {Γ r s t} : PSubRow Γ r s → PSubRow Γ s t → PSubRow Γ r t
  | var_ub {Γ a lb ub} : (a, lb, ub) ∈ Γ → PSubRow Γ [.fvar a] ub
  | var_lb {Γ a lb ub} : (a, lb, ub) ∈ Γ → PSubRow Γ lb [.fvar a]

/-- Polymorphic subtyping (F-sub style) under a context. -/
inductive PSubTy : Context → PTy → PTy → Prop
  | refl (Γ t) : PSubTy Γ t t
  | trans {Γ a b c} : PSubTy Γ a b → PSubTy Γ b c → PSubTy Γ a c
  | mono {Γ t u} : SubTy t u → PSubTy Γ (.mono t) (.mono u)
  | fn {Γ a1 a2 b1 b2} : PSubTy Γ a2 a1 → PSubTy Γ b1 b2 → PSubTy Γ (.fn a1 b1) (.fn a2 b2)
  | shape {Γ r1 r2} : PSubRow Γ r1 r2 → PSubTy Γ (.shape r1) (.shape r2)
  | all {Γ lb1 ub1 body1 lb2 ub2 body2} (L : List ℕ) :
      PSubRow Γ lb1 lb2 → PSubRow Γ ub2 ub1 →
      (∀ a, a ∉ L → PSubTy ((a, lb2, ub2) :: Γ) (body1.open_ a) (body2.open_ a)) →
      PSubTy Γ (.all lb1 ub1 body1) (.all lb2 ub2 body2)

/-! ## Sanity checks -/

/-- A row variable is below its declared upper bound (at the shape level). -/
example {Γ : Context} {a lb ub} (h : (a, lb, ub) ∈ Γ) :
    PSubTy Γ (.shape [.fvar a]) (.shape ub) :=
  .shape (.var_ub h)

/-- A row variable is above its declared lower bound. -/
example {Γ : Context} {a lb ub} (h : (a, lb, ub) ∈ Γ) :
    PSubTy Γ (.shape lb) (.shape [.fvar a]) :=
  .shape (.var_lb h)

/-- `fn` is antitone in the argument: a wider argument type gives a smaller function type. -/
example {Γ : Context} {a1 a2 b : PTy} (h : PSubTy Γ a2 a1) :
    PSubTy Γ (.fn a1 b) (.fn a2 b) :=
  .fn h (.refl Γ b)

/-- A bounded `∀` whose interval is widened on both ends is a subtype (kernel F-sub),
    when the bodies coincide. -/
example {Γ : Context} {lb1 ub1 lb2 ub2 : List PSpread} {body : PTy}
    (hlb : PSubRow Γ lb1 lb2) (hub : PSubRow Γ ub2 ub1) :
    PSubTy Γ (.all lb1 ub1 body) (.all lb2 ub2 body) :=
  .all [] hlb hub (fun a _ => .refl _ (body.open_ a))

end Splat.Poly
