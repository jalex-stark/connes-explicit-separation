import Connes.GapFormal.BlockJoint

/-! costscaleprice.tex and costenergy.tex eq:varD. Absorb the incidence
term and check both rounded coefficients. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Prompt
open Block Bill

/-- Bound the square root of a sum by the sum of square roots (eq:varD). -/
lemma root_sum {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    √(x+y) ≤ √x+√y := by
  rw [sqrt_le_iff,add_sq,sq_sqrt p,sq_sqrt q]
  exact ⟨by positivity,by linarith only [mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]⟩

/-- Absorb the incidence term and verify the rounded linear coefficients (eq:varD). -/
lemma absorb {X E D : ℝ} (p : 0 ≤ X) (r : 0 ≤ D)
    (l : √X ≤ √(Grove.h*E) + √(W.s₀*(X+Block.blend*D))) :
    √X ≤ wedge (√D) (√E) := by
  have a : 0 ≤ W.s₀ := by norm_num [W.s₀]
  have b : 0 ≤ Block.blend := by norm_num [Block.blend]
  have v : √W.s₀ ≤ 8053/1000000 := by rw [sqrt_le_iff]; norm_num [W.s₀]
  have w : √Grove.h ≤ 7308/1000000 := by rw [sqrt_le_iff]; norm_num [Grove.h]
  have z : √Block.blend ≤ 719363/1000000 := by rw [sqrt_le_iff]; norm_num [Block.blend]
  rw [sqrt_mul h_pos.le,sqrt_mul a] at l
  have m := root_sum p (mul_nonneg b r)
  rw [sqrt_mul b] at m
  have f := mul_le_mul_of_nonneg_right v (sqrt_nonneg (X+Block.blend*D))
  have g := mul_le_mul_of_nonneg_right w (sqrt_nonneg E)
  have k := mul_le_mul_of_nonneg_right z (sqrt_nonneg D)
  unfold wedge varScale energyScale
  linarith only [l,m,f,g,k,sqrt_nonneg E,sqrt_nonneg D]

#print axioms absorb
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice
