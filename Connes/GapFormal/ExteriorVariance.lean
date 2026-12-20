import Connes.GapFormal.Prices

/-! Dinur/paper/costweighted.tex eq:tilt. Taking the covariance
after combining the two terms improves the exterior price. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι}

namespace Family

variable (L : Family p ι) (a : ι → ℂ)

/-- Twice the supported vector minus the projection of the comparison vector (eq:tilt). -/
def reflected (x : X) := (2:ℝ) • L.U x-L.applied a x

/-- Average the reflected family before applying the covariance bound (eq:tilt). -/
lemma mean_reflected :
    p.mean (L.reflected a) = (2:ℝ) • p.mean L.U-L.M *ᵥ a := by
  unfold reflected
  rw [mean_diff,L.mean_applied]
  simp only [Draw.mean,Finset.smul_sum,smul_comm (2:ℝ)]

/-- Variance of 2U-Pa at a shifted inverse (eq:tilt). -/
theorem reflected_variance (hs : 0 ≤ σ)
    (ha : L.M *ᵥ a + σ • a = p.mean L.U) :
    var p (L.reflected a) ≤ 4*var p L.U := by
  have e : p.E (fun x => N₂ (L.reflected a x)) =
      4*p.E (fun x => N₂ (L.U x)) + ip a (L.M *ᵥ a) - 4*ip (p.mean L.U) a := by
    have h (x) : ip (L.U x) (L.applied a x) = ip (L.U x) a :=
      (L.orth x).reduce _ _ (L.fixed x)
    simp only [reflected,sq_sub,sq_scale,ip_smul_l,h,p.sub,p.add,p.scale,L.energy,p.ip_mean]
    ring
  have h := var_nn p (L.applied a)
  rw [L.var_applied] at h
  rw [var,e,mean_reflected,sq_sub,sq_scale,ip_smul_l,var]
  have ht : ip (p.mean L.U) a - ip (p.mean L.U) (L.M *ᵥ a) =
      ip a (L.M *ᵥ a)-N₂ (L.M *ᵥ a) + σ*ip a (a-L.M *ᵥ a) := by
    rw [← ha,ip_add_l,ip_add_l,ip_sym (L.M *ᵥ a) a,ip_self,ip_smul_l,
      ip_smul_l,ip_sub_r]
    ring
  linarith only [ht,h,mul_nonneg hs (L.outside_nn a)]

end Family

#print axioms Family.mean_reflected
#print axioms Family.reflected_variance
end MIPStar.GapFormal.Moving
