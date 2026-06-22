import Splat.Syntax

/-!
# Polymorphic layer: syntax (locally nameless)

A stratum on top of the monotype substrate (`Splat.Syntax`) with function types and
**bounded universal quantification over row variables**, F-sub style:

  `all lb ub body`  ≅  `∀ (lb <:_row · <:_row ub). body`   (binds the row variable in `body`)

Row variables use a **locally-nameless** representation: `bvar i` is a bound variable (de
Bruijn index, counting enclosing `all` binders), `fvar a` is a free variable (an *atom*,
`a : ℕ`).  Row variables occur only as spread elements (`PSpread`); the field types inside
inline shapes stay closed monotypes (`Ty`/`FieldDesc`) — that already covers the intended
examples like `∀ T. shape(|{y:bool}, T|) → shape(|{z:bool}, T|) → int`.

This file gives the syntax plus the core LN operations: variable opening (`openRec`/`open_`)
and the free-atom set (`fv`).  Local closure, substitution, and the subtyping relation come
next.
-/

namespace Splat.Poly

/-- A spread element of a polymorphic row: an inline closed simple row, a bound row
    variable, or a free row variable. -/
inductive PSpread where
  | elem : List (Label × FieldDesc) → Ty → PSpread
  | bvar : ℕ → PSpread
  | fvar : ℕ → PSpread

/-- A polymorphic type. -/
inductive PTy where
  | mono  : Ty → PTy                              -- a closed monotype leaf
  | shape : List PSpread → PTy                    -- a shape over a polymorphic spread row
  | fn    : PTy → PTy → PTy                       -- function type
  | all   : List PSpread → List PSpread → PTy → PTy  -- `∀ (lb <:_row #0 <:_row ub). body`

/- ## Variable opening -/

/-- Open a spread element: replace bound variable `k` by the free atom `a`. -/
def PSpread.openRec (k a : ℕ) : PSpread → PSpread
  | .bvar i => if i = k then .fvar a else .bvar i
  | .fvar b => .fvar b
  | .elem fs u => .elem fs u

/-- Open a polymorphic type: replace bound variable `k` by the free atom `a`.  Under an
    `all` binder the index increments (the bound row variable of `body` is `bvar 0`). -/
def PTy.openRec (k a : ℕ) : PTy → PTy
  | .mono t => .mono t
  | .shape es => .shape (es.map (PSpread.openRec k a))
  | .fn x y => .fn (x.openRec k a) (y.openRec k a)
  | .all lb ub body =>
      .all (lb.map (PSpread.openRec k a)) (ub.map (PSpread.openRec k a)) (body.openRec (k + 1) a)

/-- Open the outermost binder of `t` with atom `a`. -/
def PTy.open_ (a : ℕ) (t : PTy) : PTy := t.openRec 0 a

/- ## Free atoms -/

/-- The free atoms of a spread element. -/
def PSpread.fv : PSpread → List ℕ
  | .fvar a => [a]
  | _ => []

/-- The free atoms of a polymorphic type. -/
def PTy.fv : PTy → List ℕ
  | .mono _ => []
  | .shape es => es.flatMap PSpread.fv
  | .fn x y => x.fv ++ y.fv
  | .all lb ub body => lb.flatMap PSpread.fv ++ ub.flatMap PSpread.fv ++ body.fv

/- ## Substitution

Instantiating a row variable replaces it by a whole *row* (`List PSpread`), so a free
variable `fvar a` is *spliced* — substitution on spreads is a `flatMap`.  As usual for
locally-nameless, substitution assumes the replacement row is locally closed (no shifting). -/

/-- Substitute the free atom `a` by the row `R` in a spread element (splicing). -/
def PSpread.subst (a : ℕ) (R : List PSpread) : PSpread → List PSpread
  | .fvar b => if b = a then R else [.fvar b]
  | .bvar i => [.bvar i]
  | .elem fs u => [.elem fs u]

/-- Substitute the free atom `a` by the row `R` in a polymorphic type. -/
def PTy.subst (a : ℕ) (R : List PSpread) : PTy → PTy
  | .mono t => .mono t
  | .shape es => .shape (es.flatMap (PSpread.subst a R))
  | .fn x y => .fn (x.subst a R) (y.subst a R)
  | .all lb ub body =>
      .all (lb.flatMap (PSpread.subst a R)) (ub.flatMap (PSpread.subst a R)) (body.subst a R)

/- ## Local closure

A type is *locally closed* when every bound variable is captured by an enclosing `all`.
Bounds (`lb`/`ub`) of a locally-closed type carry no dangling bound variable; the body's
own variable is handled by opening (cofinite quantification). -/

/-- A spread element is locally closed (no dangling bound variable). -/
inductive PSpread.Lc : PSpread → Prop
  | elem {fs u} : PSpread.Lc (.elem fs u)
  | fvar {a} : PSpread.Lc (.fvar a)

/-- A polymorphic type is locally closed. -/
inductive PTy.Lc : PTy → Prop
  | mono {t} : PTy.Lc (.mono t)
  | shape {es} : (∀ e ∈ es, PSpread.Lc e) → PTy.Lc (.shape es)
  | fn {x y} : PTy.Lc x → PTy.Lc y → PTy.Lc (.fn x y)
  | all {lb ub body} (L : List ℕ) :
      (∀ e ∈ lb, PSpread.Lc e) → (∀ e ∈ ub, PSpread.Lc e) →
      (∀ a, a ∉ L → PTy.Lc (body.open_ a)) → PTy.Lc (.all lb ub body)

/- ## Substituting a fresh atom is a no-op -/

theorem PSpread.subst_fresh {a : ℕ} {R : List PSpread} {e : PSpread} (h : a ∉ e.fv) :
    e.subst a R = [e] := by
  cases e with
  | fvar b =>
    simp only [PSpread.fv, List.mem_singleton] at h
    have hba : b ≠ a := fun hb => h hb.symm
    simp only [PSpread.subst, if_neg hba]
  | bvar i => rfl
  | elem fs u => rfl

theorem substSpreads_fresh {a : ℕ} {R : List PSpread} :
    ∀ {es : List PSpread}, (∀ e ∈ es, a ∉ e.fv) → es.flatMap (PSpread.subst a R) = es
  | [], _ => rfl
  | e :: es, h => by
    rw [List.flatMap_cons, PSpread.subst_fresh (h e List.mem_cons_self),
      substSpreads_fresh (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    rfl

theorem PTy.subst_fresh {a : ℕ} {R : List PSpread} :
    ∀ {t : PTy}, a ∉ t.fv → t.subst a R = t
  | .mono _, _ => rfl
  | .shape es, h => by
    simp only [PTy.fv] at h
    simp only [PTy.subst, substSpreads_fresh (fun e he hc => h (List.mem_flatMap.mpr ⟨e, he, hc⟩))]
  | .fn x y, h => by
    simp only [PTy.fv, List.mem_append, not_or] at h
    simp only [PTy.subst, PTy.subst_fresh h.1, PTy.subst_fresh h.2]
  | .all lb ub body, h => by
    simp only [PTy.fv, List.mem_append, not_or] at h
    obtain ⟨⟨hlb, hub⟩, hbody⟩ := h
    simp only [PTy.subst,
      substSpreads_fresh (fun e he hc => hlb (List.mem_flatMap.mpr ⟨e, he, hc⟩)),
      substSpreads_fresh (fun e he hc => hub (List.mem_flatMap.mpr ⟨e, he, hc⟩)),
      PTy.subst_fresh hbody]

end Splat.Poly
