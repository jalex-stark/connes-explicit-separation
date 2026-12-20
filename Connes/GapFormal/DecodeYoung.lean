import Connes.GapFormal.DecodeCoarse

/-! costrank.tex. Inner-product error from within-line variation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill


/-- The fluctuation of a vector array is nonnegative (sec:directions). -/
lemma fluct_pos (p : Draw A) (f : A → B → ℝ) : 0 ≤ fluct p f :=
  sub_nonneg.mpr (avg_mass p f)

/-- Apply a weighted square inequality to one centered product (sec:directions). -/
lemma young_one (x y z u : ℝ) :
    2*(x*y-x*z) ≤ 2*(u*y-u*z) + slack*(x-u)^2 + slack⁻¹*(y-z)^2 := by
  apply le_of_mul_le_mul_left _ slack_ok
  rw [mul_add,← mul_assoc slack slack⁻¹,mul_inv_cancel₀ slack_ok.ne']
  linarith only [sq_nonneg (slack*(x-u)-(y-z))]

/-- Apply the weighted bound to the vector inner product (sec:directions). -/
lemma young_sum (x y z u : A → ℝ) :
    2*(inner x y-inner x z) ≤ 2*(inner u y-inner u z) +
      slack*dist x u + slack⁻¹*dist y z := by
  have k := sum_le_sum (s:=univ) fun i _ => young_one (x i) (y i) (z i) (u i)
  simp only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib] at k
  exact k

/-- Charge the within-line inner product change to two fluctuation terms (sec:directions). -/
theorem fine_line (p : Draw B) (x y : B → A → ℝ) (u : A → ℝ) :
    2*(p.E (fun i => inner (x i) (y i)) - p.E (fun i => inner (x i) (meanV p y))) ≤
      slack*p.E (fun i => dist (x i) u) + slack⁻¹*fluct p y := by
  have k := p.mono fun i => young_sum (x i) (y i) (meanV p y) u
  rw [p.scale,p.sub,p.add,p.add,p.scale,p.sub,inner_avg,p.const,sub_self,mul_zero,
    zero_add,p.scale,p.scale,avg_dist] at k
  exact k

#print axioms fine_line
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
