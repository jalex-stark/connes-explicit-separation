import Connes.GapFormal.FlowLipschitz

/-! costreuse.tex eq:returncost. Square payment at both penalties. -/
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
open HS Channel Wire Leakage


namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open Penalty
variable {x y r : ℝ}


/-- The immediate square and discounted second slack share the initial square (eq:returncost). -/
theorem paired_square (x : ℝ) : first x^2+decay*(β-second x)^2 ≤ (β-x)^2 := by
  rcases le_or_gt x 1 with a|a
  · rw [second_zero a,first,max_eq_left (sub_nonneg.mpr a)]
    norm_num [β,stretch,decay]
    linarith only [a]
  rw [first,max_eq_right (sub_nonpos.mpr a.le),zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  have h : β-second x ≤ stretch*max (β-x) 0 :=
    sub_le_comm.mp (le_max_left _ _)
  have f := pow_le_pow_left₀ (sub_nonneg.mpr (second_le x)) h 2
  rw [mul_pow] at f
  rw [decay,one_div,inv_mul_le_iff₀ (pow_pos stretch_pos 2)]
  refine f.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rcases le_total 0 (β-x) with g|g
  · rw [max_eq_left g]
  rw [max_eq_right g]
  simpa using sq_nonneg (β-x)

/-- The energy coefficient covers the immediate cost (eq:returncost). -/
lemma spend_energy : spend*lam ≤ ce := by norm_num [spend,lam,ce,mult,z,θ]

/-- The variance coefficient covers the immediate price (eq:returncost). -/
lemma spend_price : θ*spend*lam ≤ c₀/f₀ := by
  norm_num [spend,lam,θ,c₀,f₀,β]

#print axioms paired_square
#print axioms spend_energy
#print axioms spend_price
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
