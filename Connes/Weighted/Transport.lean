module

public import Connes.Weighted.Surface
public import Connes.Cut.Round
public import Connes.FiveSharp.WeightedNear

@[expose] public section
/-! Compression with normalization by the rank. The two source
letters in a weighted test induce an ordinary estimate in the
corner, with the sum of the intertwining errors. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Matrix FiveSharp ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n : ℕ}

def Lift (F : Matrix (Fin d) (Fin n) ℂ) (x : UnitaryMatrix d) (y : UnitaryMatrix n)
    (e : ℝ) : Prop := Cut.Cross F x y (e * Real.sqrt n)

namespace Lift
variable {F : Matrix (Fin d) (Fin n) ℂ} {x z : UnitaryMatrix d} {y w : UnitaryMatrix n}
  {α β γ : ℝ}

theorem one (F : Matrix (Fin d) (Fin n) ℂ) : Lift F 1 1 0 := by
  rw [Lift,zero_mul]
  exact Cut.Cross.one _

theorem neg (F : Matrix (Fin d) (Fin n) ℂ) : Lift F (-1) (-1) 0 := by
  change rectHSNorm 1 ((-(1:CMatrix d))*F - F*(-(1:CMatrix n))) ≤ _
  simp

theorem mono (h : Lift F x y α) (m : α ≤ β) : Lift F x y β :=
  le_trans h (mul_le_mul_of_nonneg_right m (Real.sqrt_nonneg _))

theorem mul (a : Lift F x y α) (b : Lift F z w β) : Lift F (x*z) (y*w) (α+β) := by
  rw [Lift, add_mul]
  exact Cut.Cross.mul a b

theorem inv (a : Lift F x y α) : Lift F x⁻¹ y⁻¹ α :=
  Cut.Cross.inv a

theorem ad (a : Lift F x y α) (b : Lift F z w β) :
    Lift F (ConnesSeven.ad x z) (ConnesSeven.ad y w) (2*α+β) := by
  rw [show 2*α+β = α+β+α by ring]
  exact (a.mul b).mul a.inv

theorem ck (a : Lift F x y α) (b : Lift F z w β) :
    Lift F (ConnesSeven.ck x z) (ConnesSeven.ck y w) (2*(α+β)) := by
  rw [show 2*(α+β) = α+β+(β+α) by ring]
  exact (a.mul b).mul (b.mul a).inv

theorem pow (a : Lift F x y α) (j : ℕ) : Lift F (x^j) (y^j) (j*α) := by
  induction j with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul]; exact one _
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul a

end Lift

variable [NeZero d] {P : CMatrix d} {F : Matrix (Fin d) (Fin P.rank) ℂ}
  {x z : UnitaryMatrix d} {y w : UnitaryMatrix P.rank} {α β γ : ℝ}

theorem raw_corner (hp : IsStarProjection P) {Z : CMatrix d}
    (hz : hsNorm Z ≤ γ * hsNorm P) : rectHSNorm 1 Z ≤ γ * Real.sqrt P.rank := by
  have hv : Real.sqrt P.rank = rectHSNorm 1 P := by
    rw [← Cut.mass_eq_rank hp, Real.sqrt_sq (rectHSNorm_nonneg _ _)]
  rw [hv, raw_hs, raw_hs, mul_left_comm γ]
  exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

theorem lift_one (hp : IsStarProjection P) (hi : Fᴴ * F = 1) (hf : F * Fᴴ = P)
    (hx : disp x P ≤ α * hsNorm P) : ∃ y, Lift F x y α := by
  obtain ⟨v,_,h⟩ := exists_matrixFrameCompressionUnitary 1 hp hi hf x
  rw [disp_eq] at hx
  exact ⟨v, ((sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp h).trans
    (raw_corner hp hx)⟩

theorem lift_pair [NeZero P.rank] (hp : IsStarProjection P)
    (hi : Fᴴ * F = 1) (hf : F * Fᴴ = P)
    (hx : Lift F x y α) (hz : Lift F z w β)
    (hw : WeightedNear P (γ * hsNorm P) x z) :
    Near (α+β+γ) y w := by
  have e : F * (y.val-w.val) = (F*y.val-x.val*F) + (z.val*F-F*w.val) +
      (x.val-z.val)*F := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have h1 : rectHSNorm 1 (F*y.val-x.val*F) ≤ α * Real.sqrt P.rank := by
    rw [rectHSNorm_sub_comm]
    exact hx
  have h2 : rectHSNorm 1 (z.val*F-F*w.val) ≤ β * Real.sqrt P.rank := hz
  have h3 : rectHSNorm 1 ((x.val-z.val)*F) ≤ γ * Real.sqrt P.rank := by
    rw [← rectHSNorm_mul_frame_adjoint 1 hi _, Matrix.mul_assoc, hf]
    exact raw_corner hp hw
  have v : 0 < (P.rank : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  change hsNorm (y.val-w.val) ≤ α+β+γ
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr v)).mp
  rw [← raw_hs, ← rectHSNorm_frame_mul 1 hi, e, mul_comm (Real.sqrt _), add_mul, add_mul]
  exact (rectHSNorm_add_le _ _ _).trans (add_le_add
    ((rectHSNorm_add_le _ _ _).trans (add_le_add h1 h2)) h3)

#print axioms lift_one
#print axioms lift_pair
end MIPStar.Connes.Weighted
