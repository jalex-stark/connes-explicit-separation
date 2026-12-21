import Connes.Phase3Obstruction.BriskBill
import Connes.Phase3Obstruction.BriskShade
import Connes.Phase3Obstruction.FareSigns

/-! Transfer a residual through a mixture of conjugations. Apply the
Young inequality from Exchange with the two coefficients supplied
separately for each class of test. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Hinge Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 760000
noncomputable section
variable {d : ℕ} {F : Chan d}

private def score (D : CMatrix d) (x y : UnitaryMatrix d) (γ : ℝ) : Chan d →ₗ[ℝ] ℝ where
  toFun G := price x y (G (D^2)) + 2*γ * (metric d).dot (G D) D
  map_add' G H := by
    simp only [LinearMap.add_apply,map_add,(metric d).add]
    ring
  map_smul' r G := by
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,(metric d).scale]
    ring

private theorem shift_square (D : CMatrix d) (u : UnitaryMatrix d) :
    disp u D^2 = 2 * (hsNorm D^2 - (metric d).dot (act u D) D) := by
  rw [disp,← metric_self,(metric d).sub,(metric d).sub',(metric d).sub',
    (metric d).flip D (act u D),act_dot,metric_self]
  ring

variable {D X : CMatrix d} {ε L : ℝ}

def RateAt (D X : CMatrix d) (L β γ : ℝ) :=
  ∀ {u v : UnitaryMatrix d} {e : ℝ}, WeightedNear D e u v → price u v X ≤ β*e^2 + γ*L

theorem priceTransfer (h : Mixed F) (hd : IsSelfAdjoint D) (hl : pot D (F D) ≤ L)
    {β γ : ℝ} (hb : 0 ≤ β) (hg : 0 ≤ γ)
    (inequality : ∀ r s : ℝ, (r+2*s)^2 ≤ β*r^2+γ*s^2) :
    RateAt D (F (D^2)) L β γ := by
  intro x y e he
  have h0 : ∀ u : UnitaryMatrix d, score D x y γ (act u) ≤
      β*e^2 + 2*γ*hsNorm D^2 := by
    intro u
    change price x y (act u (D^2)) + 2*γ * (metric d).dot (act u D) D ≤ _
    rw [price_act,price_sq _ _ hd]
    have t := he.right u
    unfold WeightedNear at t
    have b := pow_le_pow_left₀ (hsNorm_nonneg _) t 2
    linarith only [b,inequality e (disp u D),congrArg (fun x => γ*x) (shift_square D u)]
  have v := h _ _ h0
  change price x y (F (D^2)) + 2*γ * (metric d).dot (F D) D ≤ _ at v
  linarith only [v,mul_le_mul_of_nonneg_left ((pot_bound D (F D)).trans hl) hg]

structure Tuned (D X : CMatrix d) (L : ℝ) : Prop where
  plain : Rate D X L
  cheap : RateAt D X L 17 (17/4)
  middle : RateAt D X L 5 5
  costly : RateAt D X L (4/3) 16

theorem tuned (h : Mixed F) (hd : IsSelfAdjoint D) (hl : pot D (F D) ≤ L) :
    Tuned D (F (D^2)) L := by
  refine ⟨standardRate h hd hl,?_,?_,?_⟩
  · apply priceTransfer h hd hl (by norm_num) (by norm_num)
    intro r s
    linarith only [sq_nonneg (8*r-s)]
  · apply priceTransfer h hd hl (by norm_num) (by norm_num)
    intro r s
    linarith only [sq_nonneg (2*r-s)]
  · apply priceTransfer h hd hl (by norm_num) (by norm_num)
    intro r s
    linarith only [sq_nonneg (r-6*s)]

#print axioms tuned
end
end MIPStar.Connes.Phase3Obstruction.Fare
