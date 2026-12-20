import Connes.GapFormal.WideCoarse

/-! costrank.tex. Fine covariance and total variation for the rank profiles. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Weight in the within-line covariance estimate for raw reports (sec:directions). -/
def slack : ℝ := 7/100
/-- The raw covariance weight is positive (sec:directions). -/
lemma slack_ok : 0 < slack := by norm_num [slack]
/-- Separate one scalar cross term with the chosen quadratic weights (sec:directions). -/
lemma young_one (x y z u : ℝ) :
    2*(x*y-x*z) ≤ 2*(u*y-u*z) + slack*(x-u)^2 + slack⁻¹*(y-z)^2 := by
  apply le_of_mul_le_mul_left _ slack_ok
  rw [mul_add,← mul_assoc slack slack⁻¹,mul_inv_cancel₀ slack_ok.ne']
  linarith only [sq_nonneg (slack*(x-u)-(y-z))]

/-- Sum the weighted estimate over all profile components (sec:directions). -/
lemma young_sum (x y z u : A → ℝ) :
    2*(Grove.Decode.inner x y-Grove.Decode.inner x z) ≤
      2*(Grove.Decode.inner u y-Grove.Decode.inner u z) +
      slack*Grove.Decode.dist x u + slack⁻¹*Grove.Decode.dist y z := by
  have k := sum_le_sum (s:=univ) fun i _ => young_one (x i) (y i) (z i) (u i)
  simp only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib] at k
  exact k

/-- Control the inner product change on one line by both variances (sec:directions). -/
theorem fine_line (p : Draw B) (x y : B → A → ℝ) (u : A → ℝ) :
    2*(p.E (fun i => Grove.Decode.inner (x i) (y i)) -
      p.E (fun i => Grove.Decode.inner (x i) (meanV p y))) ≤
      slack*p.E (fun i => Grove.Decode.dist (x i) u) + slack⁻¹*fluct p y := by
  have k := p.mono fun i => young_sum (x i) (y i) (meanV p y) u
  rw [p.scale,p.sub,p.add,p.add,p.scale,p.sub,inner_avg,p.const,sub_self,mul_zero,
    zero_add,p.scale,p.scale,avg_dist] at k
  exact k

variable (u : V F → B → ℝ) (p : Lines F → F → B → ℝ)


/-- Mean profile along a raw line (sec:directions). -/
def groupMean (w : Lines F) := meanV (Par) (p w)
/-- Mean pairing of point and observed profiles (sec:directions). -/
def jointMean := (Lns).E fun w => (Par).E fun t => Grove.Decode.inner (u (run w t)) (p w t)
/-- Mean of the line profiles (sec:directions). -/
def overall := meanV (Lns) (groupMean p)
/-- Covariance of point and observed profiles (sec:directions). -/
def cov := jointMean u p - Grove.Decode.inner (meanV (Pts) u) (overall p)
/-- Sum of the point and line profile fluctuations (sec:directions). -/
def totalVar := fluct (Pts) u + fluct (Lns) (groupMean p)
/-- Mean within-line fluctuation (sec:directions). -/
def internalVar := (Lns).E fun w => fluct (Par) (p w)

/-- Bound the part of the covariance due to within-line changes (sec:directions). -/
lemma fine :
    2*(jointMean u p - (Lns).E fun w =>
        (Par).E fun t => Grove.Decode.inner (u (run w t)) (groupMean p w)) ≤
    slack*fluct (Pts) u + slack⁻¹*internalVar p := by
  have k := (Lns).mono fun w => fine_line (Par) (fun t => u (run w t)) (p w) (meanV (Pts) u)
  rw [Draw.scale,Draw.sub,Draw.add,Draw.scale,Draw.scale,
    points (F:=F) (fun x => Grove.Decode.dist (u x) (meanV (Pts) u)),avg_dist] at k
  exact k

/-- Combine the two covariance contributions at the raw incidence rates (sec:directions). -/
theorem cov_upper (q : Fintype.card F = 2^18) :
    2*cov u p ≤ (radius+slack)*totalVar u p + slack⁻¹*internalVar p := by
  have k := fine u p
  have h := coarse q u (groupMean p)
  have i := mul_nonneg slack_ok.le (fluct_pos (Lns) (groupMean p))
  unfold cov totalVar overall
  linarith only [k,h,i]

/-- Mean squared distance of the incident profiles (sec:directions). -/
def jointDist := (Lns).E fun w => (Par).E fun t => Grove.Decode.dist (u (run w t)) (p w t)
/-- Average squared mass of the observed profiles (sec:directions). -/
def secondMoment := (Lns).E fun w => (Par).E fun t => mass (p w t)

/-- Express mean squared distance using the second moments and pairing (sec:directions). -/
lemma joint_dist_eq :
    jointDist u p = (Pts).E (fun x => mass (u x))+secondMoment p-2*jointMean u p := by
  simp only [jointDist,Grove.Decode.dist_eq,Draw.sub,Draw.add,Draw.scale,
    points (F:=F) (fun x => mass (u x))]
  rfl

/-- Averaging over line parameters can only reduce the second moment (sec:directions). -/
lemma group_mass :
    (Lns).E (fun w => mass (groupMean p w)) ≤ secondMoment p :=
  (Lns).mono fun w => avg_mass (Par) (p w)

/-- Use the joint distance to lower bound the covariance (sec:directions). -/
lemma cov_lower : totalVar u p - 2*cov u p ≤ jointDist u p := by
  have i := dist_pos (meanV (Pts) u) (overall p)
  rw [Grove.Decode.dist_eq] at i
  rw [joint_dist_eq]
  unfold totalVar fluct cov
  change _ + (_ - mass (overall p)) - _ ≤ _
  linarith only [group_mass p,i]


#print axioms cov_upper
#print axioms cov_lower
end MIPStar.GapFormal.ScalePrice.Wide
