import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.HarmonicDrift
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching

/-! costrank.tex. Covariance of any point vector with a line vector. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. Inner-product error from within-line variation. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill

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

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. Joint covariance with the conditional rank vector. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable (u : Point F → B → ℝ) (p : Line F → F → B → ℝ)

/-- Mean rank vector along each line (sec:directions). -/
def groupMean (w : Line F) := meanV (Par) (p w)

/-- Mean pairing of the point vector and the report vector on incidences (sec:directions). -/
def jointMean := (Lns).E fun w => (Par).E fun t => inner (u (run w t)) (p w t)

/-- Overall mean of the line rank vectors (sec:directions). -/
def overall := meanV (Lns) (groupMean p)

/-- Excess joint pairing over the pairing of the means (sec:directions). -/
def cov := jointMean u p - inner (meanV (Pts) u) (overall p)

/-- Sum of point and line mean fluctuations (sec:directions). -/
def totalVar := fluct (Pts) u + fluct (Lns) (groupMean p)

/-- Mean of the fluctuations within individual lines (sec:directions). -/
def internalVar := (Lns).E fun w => fluct (Par) (p w)

/-- Control the covariance contribution from variation within a line (sec:directions). -/
lemma fine :
    2*(jointMean u p - (Lns).E fun w =>
        (Par).E fun t => inner (u (run w t)) (groupMean p w)) ≤
    slack*fluct (Pts) u + slack⁻¹*internalVar p := by
  have k := (Lns).mono fun w => fine_line (Par) (fun t => u (run w t)) (p w) (meanV (Pts) u)
  rw [Draw.scale,Draw.sub,Draw.add,Draw.scale,Draw.scale,
    on_point (fun x => dist (u x) (meanV (Pts) u)),avg_dist] at k
  exact k

/-- Combine the incidence and within-line covariance bounds (sec:directions). -/
theorem cov_upper [CharP F 2] (q : Fintype.card F = 2^18) :
    2*cov u p ≤ (radius+slack)*totalVar u p + slack⁻¹*internalVar p := by
  have k := fine u p
  have h := coarse q u (groupMean p)
  have i := mul_nonneg slack_ok.le (fluct_pos (Lns) (groupMean p))
  unfold cov totalVar overall
  linarith only [k,h,i]

/-- Mean squared distance of incident point and report vectors (sec:directions). -/
def jointDist := (Lns).E fun w => (Par).E fun t => dist (u (run w t)) (p w t)

/-- Mean squared mass of the report vectors (sec:directions). -/
def secondMoment := (Lns).E fun w => (Par).E fun t => mass (p w t)

/-- Expand the joint squared distance using the two masses and joint pairing (sec:directions). -/
lemma joint_dist_eq :
    jointDist u p = (Pts).E (fun x => mass (u x))+secondMoment p-2*jointMean u p := by
  simp only [jointDist,dist_eq,Draw.sub,Draw.add,Draw.scale,on_point (fun x => mass (u x))]
  rfl

/-- Averaging within lines cannot increase the second moment (sec:directions). -/
lemma group_mass :
    (Lns).E (fun w => mass (groupMean p w)) ≤ secondMoment p :=
  (Lns).mono fun w => avg_mass (Par) (p w)

/-- Bound total fluctuation minus twice covariance by the joint squared distance
(sec:directions). -/
lemma cov_lower : totalVar u p - 2*cov u p ≤ jointDist u p := by
  have i := dist_pos (meanV (Pts) u) (overall p)
  rw [dist_eq] at i
  rw [joint_dist_eq]
  unfold totalVar fluct cov
  change _ + (_ - mass (overall p)) - _ ≤ _
  linarith only [group_mass p,i]

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. Concrete rank variables for n=18, d=14. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open scoped ScalePrice.Grove.Decode
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable (ρ : Reports F)

/-- Shared padded alphabet for field letters and polynomial reports (sec:directions). -/
abbrev Alphabet (F : Type) := F ⊕ Word F

/-- Evaluate a degree fourteen report at a specified parameter (sec:directions). -/
def readAt (t : F) : Word F → F := evalAt (n:=13) t

/-- Two distinct reports agree only up to the degree cutoff (sec:directions). -/
lemma small_collision (q : Fintype.card F = 2^18) :
    HS.Collision (Par) readAt Grove.h := by
  have k := Wire.collision (F:=F) 13
  rw [q] at k
  intro a b n
  exact (k a b n).trans (show ((13:ℕ):ℝ)/((2^18:ℕ):ℝ) ≤ Grove.h by norm_num [Grove.h])

/-- Choose a most likely scalar value at each point (sec:directions). -/
def mode (x : Point F) := champion (pointLaw ρ x).w

/-- Sorted padded point distribution (sec:directions). -/
def U (x : Point F) := down (left (Word F) (pointLaw ρ x).w)

/-- Line report rank vector after evaluation at a parameter (sec:directions). -/
def P (w : Line F) := profile readAt (ρ w)

/-- Mean of the evaluated report rank vectors (sec:directions). -/
def Z := overall (P ρ)

/-- Mean collision excess of observations on one line (sec:directions). -/
def D (w : Line F) := delta (Par) readAt (ρ w)

/-- Mean rank vector of one line (sec:directions). -/
def R (w : Line F) := groupMean (P ρ) w

/-- Leading rank gap of one line (sec:directions). -/
def bs (w : Line F) := spread (R ρ w)

/-- Remaining mass of one line (sec:directions). -/
def ls (w : Line F) := rest (R ρ w)

/-- Centered hit statistic for the point modes along a line (sec:directions). -/
def ws (w : Line F) := signedHit (Par) readAt (mode ρ ∘ run w) (ρ w)

/-- Centered agreement of the closest report to the modes along a line (sec:directions). -/
def ss (w : Line F) := affinity (Par) readAt (mode ρ ∘ run w)

/-- Each line rank vector is a decreasing probability vector (sec:directions). -/
lemma r_shape (w : Line F) : Shape (R ρ w) := row_shape (Par) readAt (ρ w)

/-- The overall rank mean is a decreasing probability vector (sec:directions). -/
lemma z_shape : Shape (Z ρ) := shape_mean (Lns) (r_shape ρ)

/-- Mean collision excess on a line is nonnegative (sec:directions). -/
lemma d_pos (w : Line F) : 0 ≤ D ρ w :=
  (Par).nn fun t => excess_pos (ρ w) (readAt t)

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. Link scalar averages and uniform rank masses. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
local notation "Par" => (Draw.uniform F)
variable (ρ : Reports F)

/-- Sorted report vectors preserve the scalar law's squared mass (sec:directions). -/
lemma P_mass (w : Line F) (t : F) : mass (P ρ w t) = mass (localLaw ρ w t).w := by
  unfold P profile
  rw [down_mass,left_mass]
  rfl

/-- Sorted point vectors preserve the point law's squared mass (sec:directions). -/
lemma U_mass (x : Point F) : mass (U ρ x) = mass (pointLaw ρ x).w := by
  rw [U,down_mass,left_mass]

/-- Raw loss is the complement of the mean report second moment (sec:directions). -/
lemma raw_moment : rawLoss ρ = 1-secondMoment (P ρ) := by
  have k := rotate fun w t => mass (localLaw ρ w t).w
  simp only [rawLoss,secondMoment,P_mass]
  exact congrArg (fun z => 1-z) k

/-- Raw collision loss is nonnegative (sec:directions). -/
lemma raw_nn : 0 ≤ rawLoss ρ := by
  apply sub_nonneg.mpr
  refine le_trans ((Pts).mono ?_) ((Pts).const 1).le
  intro x
  exact ((Par).mono (fun s => mass_cap (nearby ρ x s))).trans ((Par).const 1).le

/-- Mean directional change is nonnegative (sec:directions). -/
lemma change_nn : 0 ≤ change ρ := (Pts).nn fun _ => (Par).nn fun _ => dist_pos _ _

/-- Express charged loss using point and report second moments (sec:directions). -/
lemma tariff_moment :
    tariff ρ = 1-secondMoment (P ρ) +
      gamma*(secondMoment (P ρ) - (Pts).E (fun x => mass (U ρ x))) := by
  have k := loss_eq ρ
  rw [loss,raw_moment] at k
  simp only [tariff,raw_moment,U_mass,gamma]
  linarith only [k]

/-- Compute a line's collision excess from its two squared masses (sec:directions). -/
lemma D_eq (w : Line F) :
    D ρ w = (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w := by
  unfold D delta extra
  rw [Draw.sub,Draw.const]
  simp only [P_mass]
  rfl

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. Between-report collisions and within-line variation. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable (ρ : Reports F)

/-- Bound average collision excess using degree and raw collision loss (sec:directions). -/
lemma d_bound (q : Fintype.card F = 2^18) :
    (1-Grove.h)*(Lns).E (D ρ) ≤ Grove.h*rawLoss ρ := by
  have k (w : Line F) : (1-Grove.h)*D ρ w ≤
      Grove.h*(1-(Par).E (fun t => mass (P ρ w t))) := by
    have e : (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w ≤
        Grove.h*(1-mass (ρ w).w) := by
      simp only [P_mass]
      exact random_excess (ρ w) (Par) readAt (small_collision q)
    rw [D_eq]
    linarith only [e]
  have i := (Lns).mono k
  rw [Draw.scale,Draw.scale,Draw.sub,Draw.const] at i
  rw [raw_moment]
  exact i

/-- Control the within-line rank variance by average collision excess (sec:directions). -/
lemma internal_le : internalVar (P ρ) ≤ (Lns).E (D ρ) := by
  refine (Lns).mono fun w => ?_
  rw [D_eq]
  exact sub_le_sub_left (random_sorted (ρ w) (Par) readAt) _

/-- Sorting contracts the incident distance to at most the directional change (sec:directions). -/
lemma dist_le : jointDist (U ρ) (P ρ) ≤ change ρ := by
  have i := incident (fun x w => dist (pointLaw ρ x).w (localLaw ρ w (x 0)).w)
  simp only [param] at i
  unfold change price nearby
  simp only [reverse_dist (pointLaw ρ _).w] at i
  rw [i]
  refine (Lns).mono fun w => (Par).mono fun t => ?_
  refine le_trans (down_contract (left (Word F) (pointLaw ρ (run w t)).w)
    (left (Word F) (localLaw ρ w t).w)) ?_
  rw [left_dist,reverse_dist]

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. Covariance and signed bounds at the decoder threshold. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open scoped ScalePrice.Grove.Decode
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable (ρ : Reports F)
variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ θ)
include q h

/-- Pay for the actual covariance at the decoder threshold (sec:directions). -/
theorem cov_paid [CharP F 2] :
    2*gamma*cov (U ρ) (P ρ) ≤ 1003/100000 := by
  refine cov_price ((cov_lower _ _).trans (dist_le ρ)) h (raw_nn ρ) (d_bound ρ q) ?_
  exact (cov_upper _ _ q).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (internal_le ρ) (inv_nonneg.mpr slack_ok.le)))

/-- Bound the averaged signed expression when mean affinity is below the cutoff (sec:directions). -/
theorem signed_small (k : (Lns).E (ss ρ) ≤ limit) :
    signedMean (Lns) (bs ρ) (ls ρ) (ws ρ) < 9/1000 := by
  have w : rawLoss ρ ≤ θ := (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 433/100) (change_nn ρ))).trans h
  refine average_signed _ _ _ _ _ _ (fun i => (r_shape ρ i).bp)
    (fun i => (r_shape ρ i).lp) (fun i => add_nonneg Grove.h_pos.le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sqrt_nonneg _)))
    (fun i => (r_shape ρ i).lu) ?_ ?_ ?_
    (root_price _ _ (d_pos ρ) w (d_bound ρ q)) k
  · intro i
    unfold ss affinity
    linarith only [best_cap (Par) readAt (mode ρ ∘ run i)]
  · exact fun i => alt2 (Par) readAt (mode ρ ∘ run i) (ρ i) Grove.h_pos.le (small_collision q)
  · exact fun i => alt1 (Par) readAt (mode ρ ∘ run i) (ρ i)

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex. The first point rank is the mode probability. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open scoped ScalePrice.Grove.Decode
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable (ρ : Reports F)

/-- The first point rank equals mean agreement with its selected mode (sec:directions). -/
lemma point_head (x : Point F) :
    U ρ x (one (Alphabet F)) = (Par).E (fun s => (nearby ρ x s).w (mode ρ x)) := by
  rw [U,padded_top]
  rfl

/-- Express the average first point rank by the modal probabilities along lines (sec:directions). -/
lemma agree_mean : meanV (Pts) (U ρ) (one (Alphabet F)) =
    (Lns).E (fun w => home (Par) readAt (mode ρ ∘ run w) (ρ w)) := by
  have k := incident (fun x w => (localLaw ρ w (x 0)).w (mode ρ x))
  simp only [param] at k
  simp only [meanV,point_head]
  exact k

/-- Compute the difference of first ranks in terms of gap and signed hits (sec:directions). -/
lemma head_diff : 2*(Z ρ (one (Alphabet F))-meanV (Pts) (U ρ) (one (Alphabet F))) =
    spread (Z ρ)-(Lns).E (ws ρ) := by
  rw [agree_mean]
  unfold ws signedHit
  rw [Draw.add,Draw.sub,Draw.const,Draw.scale]
  change _ = _ - (_+(Lns).E fun w => rest (R ρ w))
  rw [← rest_mean]
  change _ = _ - (_+rest (Z ρ))
  unfold rest spread
  ring

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex, eq:rank. Order comparisons conditional on the point. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
local notation "Par" => (Draw.uniform F)
variable (ρ : Reports F)

/-- The padded point law is the mean of padded directional laws (eq:rank). -/
lemma padded_mean (x : Point F) : left (Word F) (pointLaw ρ x).w =
    meanV (Par) (fun s => left (Word F) (nearby ρ x s).w) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr _ => exact ((Par).const 0).symm

/-- Compare sorted point and incident vectors against any decreasing reference (eq:rank). -/
lemma point_major (x : Point F) (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    inner (U ρ x) z ≤
    (Par).E fun s => inner (P ρ (name x s) (x 0)) z := by
  rw [U,padded_mean]
  exact major (Par) _ z h

/-- Test the conditional comparison with the point vector itself (eq:rank). -/
lemma point_joint (x : Point F) :
    mass (U ρ x) ≤
    (Par).E fun s => inner (U ρ x) (P ρ (name x s) (x 0)) := by
  have k := (Par).mono fun s => down_inner (left (Word F) (pointLaw ρ x).w)
    (left (Word F) (nearby ρ x s).w)
  simp only [left_inner] at k
  rw [inner_avg] at k
  change inner (pointLaw ρ x).w (pointLaw ρ x).w ≤ _ at k
  rw [inner_self] at k
  rw [U_mass]
  exact k

/-- The joint incidence pairing dominates average squared point mass (eq:rank). -/
lemma joint_ge : (Pts).E (fun x => mass (U ρ x)) ≤ jointMean (U ρ) (P ρ) := by
  have k := incident fun x w => inner (U ρ x) (P ρ w (x 0))
  simp only [param] at k
  exact ((Pts).mono (point_joint ρ)).trans k.le

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrank.tex, eq:rank. Average majorization and the spread penalty. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open scoped ScalePrice.Grove.Decode
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable (ρ : Reports F)

/-- Compare the overall rank means against any decreasing reference (eq:rank). -/
lemma global_major (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    inner (meanV (Pts) (U ρ)) z ≤ inner (Z ρ) z := by
  have k := (Pts).mono fun x => point_major ρ x z h
  rw [avg_inner,rotate (fun w t => inner (P ρ w t) z)] at k
  simp only [avg_inner] at k
  exact k

/-- Use the flattened reference vector to retain the leading rank penalty (eq:rank). -/
lemma rank_cap :
    inner (meanV (Pts) (U ρ)) (Z ρ) ≤ mass (Z ρ) -
      spread (Z ρ)*(spread (Z ρ)-(Lns).E (ws ρ))/2 := by
  rw [← head_diff]
  have k := flat_bound _ _ (global_major ρ _ (flat_desc _ (z_shape ρ)))
  linarith only [k]

/-- Apply the two-coordinate second moment bound to the actual rank profiles (eq:rank). -/
lemma rank_jensen :
    2*secondMoment (P ρ) ≥ 2*mass (Z ρ) +
    ((Lns).E (fun w => (bs ρ w)^2) - (spread (Z ρ))^2) +
    ((Lns).E (fun w => (ls ρ w)^2) - (rest (Z ρ))^2) :=
  (moment_pair (Lns) (R ρ)).trans
    (mul_le_mul_of_nonneg_left (group_mass (P ρ)) (by norm_num))

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end
