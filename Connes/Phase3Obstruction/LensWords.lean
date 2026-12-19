import Connes.Phase3Obstruction.LensRelator

/-! Split a relation between its two middle letters. The comparison
has a quadratic rather than a linear trace charge for each half.
The auxiliary measured residual only needs a hundredth of the scale.
-/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} {F : Matrix (Fin d) (Fin P.rank) ℂ}
  {x z : UnitaryMatrix d} {y w : UnitaryMatrix P.rank} {α β k j ε r : ℝ}

namespace Match

omit [NeZero d] in
theorem relax (a : Match P F x y α (α^2)) (h : α ≤ r) :
    Match P F x y r (r^2) := by
  refine ⟨a.frame,a.pos.trans h,a.edge.trans (mul_le_mul_of_nonneg_right h
    (hsNorm_nonneg _)),a.close.mono h,?_⟩
  intro T ht
  apply (a.test T ht).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [pow_le_pow_left₀ a.pos h 2]

variable [NeZero P.rank]

theorem join (a : Match P F x y α k) (b : Match P F z w β j)
    (e : 0 ≤ ε) (p : 0 ≤ r) (u : WeightedNear P (ε*hsNorm P) (x*z) 1)
    (c : (β^2 + α^2 + j + k)/2 + 2*β*ε + ε^2 ≤ r^2) : Near r (y*w) 1 := by
  have m := u.left x⁻¹
  rw [inv_mul_cancel_left,mul_one] at m
  have l := (b.compare a.inv e p m c).left y
  rwa [mul_inv_cancel] at l

theorem power (a : Match P F x y r (r^2))
    (u : WeightedNear P (r/100*hsNorm P) (x^19) 1) : Near (12*r) (y^19) 1 := by
  have p := a.pos
  rw [show (19:ℕ) = 10+9 by decide,pow_add] at u ⊢
  apply (a.pow 10).join (a.pow 9) (by positivity) (by positivity) u
  push_cast
  linarith only [sq_nonneg r]

theorem central (a : Match P F x y α k) (b : Match P F z w β j)
    (hr : 0 ≤ r) (h : α+β ≤ 11*r) (hs : k+j ≤ 11*r^2)
    (u : WeightedNear P (r/100*hsNorm P) (ConnesSeven.ck x z) 1) : Near (12*r) (ConnesSeven.ck y w) 1 := by
  have v := pow_le_pow_left₀ (add_nonneg a.pos b.pos) h 2
  apply (a.mul b).join (b.mul a).inv (by positivity) (by positivity) u
  rw [show β+α = α+β by ring]
  linarith only [v,hs,mul_le_mul_of_nonneg_right h hr,sq_nonneg r]

end Match

#print axioms Match.power
#print axioms Match.central
end MIPStar.Connes.Phase3Obstruction.Lens
