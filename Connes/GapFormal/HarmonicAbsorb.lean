import Connes.GapFormal.HarmonicControl

/-! costblock.tex eq:blockprice. Use ε=.046, bounding r only once. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage


namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Real
variable {x y c : ℝ}

variable {I J K Z E M V C T Z₀ B : ℝ}


/-- Convert the within-point bound to a root estimate (eq:blockprice). -/
lemma root_cap (m : 0 ≤ M) (u : I ≤ 4*M) : √I ≤ 2*√M := by
  rw [sqrt_le_iff,mul_pow,sq_sqrt m]
  exact ⟨by positivity,by linarith only [u]⟩

/-- Absorb the occurrence of point variation on both sides (eq:blockprice). -/
lemma absorb (m : 0 ≤ M) (i : 0 ≤ I) (v : 0 ≤ V) (u : I ≤ 4*M)
    (l : √V ≤ √(2*(Grove.h*E)) + √(W.s₀*(V+I))) :
    (1-8053/1000000)*(√M+√V) ≤ (1+8053/1000000)*√M + √(2*(Grove.h*E)) := by
  have a : 0 ≤ W.s₀ := by norm_num [W.s₀]
  have b : √W.s₀ ≤ 8053/1000000 := by rw [sqrt_le_iff]; norm_num [W.s₀]
  rw [sqrt_mul a] at l
  have g := mul_le_mul_of_nonneg_right b (sqrt_nonneg (V+I))
  linarith only [l,g,Prompt.root_sum v i,root_cap m u]

/-- Square the absorbed estimate with the fixed energy allowance (eq:blockprice). -/
lemma absorb_sq (m : 0 ≤ M) (i : 0 ≤ I) (v : 0 ≤ V) (e : 0 ≤ E) (u : I ≤ 4*M)
    (l : √V ≤ √(2*(Grove.h*E)) + √(W.s₀*(V+I))) :
    (√M+√V)^2 ≤ 1080244/1000000*M + 24684/10000000*E := by
  have a := absorb m i v u l
  have b := pow_le_pow_left₀ (by
    exact mul_nonneg (by norm_num) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) a 2
  have s := sq_nonneg ((46/1000)*(1+8053/1000000)*√M - √(2*(Grove.h*E)))
  have h := sq_sqrt (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg Grove.h_pos.le e))
  unfold Grove.h at b s h
  linarith only [b,s,h,sq_sqrt m,m,e]

#print axioms absorb_sq
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
