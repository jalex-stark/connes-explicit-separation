import Connes.GapFormal.DecodeIncident

/-! costrank.tex. Covariance of any point vector with a line vector. -/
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

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)


variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Bound covariance of scalar point and line functions by centered incidence (sec:directions). -/
lemma mixed_cov (u : Point F → ℝ) (g : Line F → ℝ) :
    2*((Lns).E (fun w => (Par).E fun t => u (run w t)*g w) - (Pts).E u * (Lns).E g) ≤
      radius * (Moving.variance (Pts) u + Moving.variance (Lns) g) := by
  have k := young (Pts) u (across g) rad_ok.1
  have i : radius⁻¹*Moving.variance (Pts) (across g) ≤
      radius*Moving.variance (Lns) g := by
    rw [inv_mul_le_iff₀ rad_ok.1,← mul_assoc,← pow_two]
    exact (across_var q g).trans (mul_le_mul_of_nonneg_right rad_ok.2 (variance_pos _ _))
  have h : (Pts).E (fun x => u x * across g x) =
      (Lns).E (fun w => (Par).E fun t => u (run w t)*g w) := by
    rw [← incident (fun x w => u x*g w)]
    simp only [across,Draw.scale]
  rw [h,across_mean] at k
  rw [mul_add]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (k.trans (add_le_add le_rfl i))

/-- Total coordinate variance (sec:directions). -/
def fluct (p : Draw A) (f : A → B → ℝ) := p.E (fun i => mass (f i)) - mass (meanV p f)

/-- Sum the scalar covariance estimates over vector coordinates (sec:directions). -/
theorem coarse (u : Point F → B → ℝ) (g : Line F → B → ℝ) :
    2*((Lns).E (fun w => (Par).E fun t => inner (u (run w t)) (g w)) -
      inner (meanV (Pts) u) (meanV (Lns) g)) ≤
    radius * (fluct (Pts) u + fluct (Lns) g) := by
  have k := sum_le_sum (s:=univ) fun i _ =>
    mixed_cov q (fun x => u x i) (fun w => g w i)
  simp only [Moving.variance,← Finset.mul_sum,sum_sub_distrib,sum_add_distrib] at k
  simp only [inner,fluct,meanV,mass,Draw.sum]
  exact k

#print axioms coarse
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
