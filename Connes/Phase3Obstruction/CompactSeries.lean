import Connes.Phase3Obstruction.ChainTight
import Connes.Phase3Obstruction.Minor
import Connes.Phase3Obstruction.Firm

/-! Consequences of the shorter series bound. In particular nine
cycles now fit inside the squared distance allowance. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 710000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {B : Six d} {δ : ℝ}

omit [NeZero d] in
theorem compactSeries {L : Fin 5 → UnitaryMatrix d} {U : Fin 95 → UnitaryMatrix d}
    (a : Series L U δ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    cost U X ≤ 96/100*totalFive L X + 22000*δ^2 := by
  have u (i : Fin 5) : disp (L i ^ 19) X ≤ 2*δ := by
    have k := (a.order i).disp hx
    have v := disp_pow (L i) 0 X
    rw [pow_zero,Nat.cast_zero,zero_mul] at v
    linarith only [k,v]
  have p (i : Fin 5) : (∑ j : F, disp (L i ^ j.val) X^2) ≤
      364*disp (L i) X^2 + 1600000*δ^2 := by
    linarith only [tightOrbit (L i) X,pow_le_pow_left₀ (disp_pos _ _) (u i) 2]
  have t := sum_le_sum (s:=univ) (fun i _ => p i)
  rw [← a.eq (fun z => disp z X ^ 2),sum_add_distrib,← mul_sum,cost_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_ofNat] at t
  unfold totalFive
  linarith only [t,show 0 ≤ ∑ i, disp (L i) X ^ 2 from sum_nonneg fun _ _ => sq_nonneg _,
    sq_nonneg δ]

end MIPStar.Connes.Phase3Obstruction
