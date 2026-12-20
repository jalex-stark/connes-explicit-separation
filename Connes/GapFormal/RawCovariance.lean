import Connes.GapFormal.RawPair

/-! costenergy.tex eq:varD. Centered Cauchy inequality on nonuniform fibres. -/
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
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

section
variable (p : Draw A) (X Y : A → ι → ℂ)
/-- Real covariance of two vector arrays (eq:varD). -/
def cov := p.E (fun i => ip (X i) (Y i)) - ip (p.mean X) (p.mean Y)

/-- Mean centered square is the variance (eq:varD). -/
lemma norm_center : p.E (fun i => N₂ (X i-p.mean X)) = var p X := by
  simp only [sq_sub,Draw.sub,Draw.add,Draw.scale,Draw.const,← Draw.ip_mean,ip_self,var]
  ring

/-- Apply Cauchy–Schwarz to the two centered arrays (eq:varD). -/
lemma cov_bound : cov p X Y ≤ √(var p X)*√(var p Y) := by
  have g (u v : ι → ℂ) : ip u v ≤ √(N₂ u)*√(N₂ v) := by
    rw [← sqrt_mul (sq_nonnegative _)]
    exact le_sqrt_of_sq_le (cauchy u v)
  have h := p.cs (fun i => sq_nonnegative (X i - p.mean X))
    (fun i => sq_nonnegative (Y i - p.mean Y))
    (fun i => g (X i-p.mean X) (Y i-p.mean Y))
  rw [norm_center,norm_center] at h
  simp only [ip_sub_r,ip_sub_l,Draw.sub,Draw.const,← Draw.mean_ip,← Draw.ip_mean] at h
  unfold cov
  linarith only [h]

end

variable (X Y : L → T → ι → ℂ)

/-- Split the overall covariance into within-line and between-line terms (eq:varD). -/
lemma split_cov :
    (Lns).E (fun w => cov (Par) (X w) (Y w)) +
    cov (Lns) (fun w => (Par).mean (X w)) (fun w => (Par).mean (Y w)) =
    (Lns).E (fun w => (Par).E fun i => ip (X w i) (Y w i)) -
    ip ((Lns).mean fun w => (Par).mean (X w)) ((Lns).mean fun w => (Par).mean (Y w)) := by
  simp only [cov,Draw.sub]
  ring

/-- Bound average within-line covariance using the two mean variances (eq:varD). -/
lemma cov_avg :
    (Lns).E (fun w => cov (Par) (X w) (Y w)) ≤
      √((Lns).E (fun w => var (Par) (X w)))*√((Lns).E (fun w => var (Par) (Y w))) :=
  (Lns).cs (fun _ => var_nn _ _) (fun _ => var_nn _ _) fun _ => cov_bound _ _ _

/-- Decompose total variance by conditioning on the line (eq:varD). -/
lemma var_split :
    (Lns).E (fun w => var (Par) (X w)) + var (Lns) (fun w => (Par).mean (X w)) =
    (Lns).E (fun w => (Par).E fun i => N₂ (X w i)) -
      N₂ ((Lns).mean fun w => (Par).mean (X w)) := by
  simp only [var,Draw.sub]
  ring

#print axioms cov_bound
#print axioms cov_avg
end Slots
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
