module

public import Connes.SquareMagic

@[expose] public section
/-! SQUARES §3.1. The two anticommutations require cancellation on
the right, for which the opposite-side measurements are used explicitly. -/
namespace MIPStar.Connes.Square

open ThomGame.Analysis
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

theorem prod_neg (a b : U d) : a*(-b) = -(a*b) :=
  Subtype.ext (Matrix.mul_neg a.val b.val)

theorem neg_prod (a b : U d) : (-a)*b = -(a*b) :=
  Subtype.ext (Matrix.neg_mul a.val b.val)

theorem inv_neg (a : U d) : (-a)⁻¹ = -a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [neg_prod,prod_neg,mul_inv_cancel,neg_neg]

namespace Magic

variable (g : Magic T ε)

/-- Both orderings of the first two columns have the same row products. -/
theorem prod (i : J) {j m : J} (h : (j = 0 ∧ m = 1) ∨ (j = 1 ∧ m = 0)) :
    g.u i j * g.u i m = g.u i 2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (g.p i).row_mul
  · exact ((g.p i).row_comm _ _).trans (g.p i).row_mul

theorem crossed {j m : J} (h : (j = 0 ∧ m = 1) ∨ (j = 1 ∧ m = 0)) :
    AtVec T (13*ε) (g.u 1 j*g.u 0 m) (-(g.u 0 m*g.u 1 j)) := by
  have a := (g.good j (by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)).right (g.mate 2 m)
  have b := (g.good m (by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide)).left
    (g.u 0 j*g.u 1 j)
  have c := b.trans a
  rw [g.prod 2 h,← g.prod 2 (Or.inl ⟨rfl,rfl⟩)] at c
  have e := (c.trans g.bad).left (g.u 0 j)⁻¹
  rw [← g.prod 0 h,← g.prod 1 h,prod_neg, mul_assoc (g.u 0 j),mul_assoc (g.u 0 j),
    inv_mul_cancel_left,inv_mul_cancel_left, ← mul_assoc, ← mul_assoc,← neg_prod] at e
  exact (e.cancel_right (g.mate 1 m)).mono (by linarith)

theorem cb : AtVec T (13*ε) (g.u 1 0*g.u 0 1) (-(g.u 0 1*g.u 1 0)) :=
  g.crossed (Or.inl ⟨rfl,rfl⟩)

theorem da : AtVec T (13*ε) (g.u 1 1*g.u 0 0) (-(g.u 0 0*g.u 1 1)) :=
  g.crossed (Or.inr ⟨rfl,rfl⟩)

#print axioms cb
#print axioms da

end Magic
end
end MIPStar.Connes.Square
