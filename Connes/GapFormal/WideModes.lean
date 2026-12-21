import Connes.GapFormal.WideLegal
import Connes.GapFormal.RawSides

/-! costrank.tex. Scalar losses for raw affine-line laws (sec:directions). -/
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

section

/-- Affine lines specified by an initial point and a direction. -/
abbrev Lines (F : Type) := V F × V F
/-- Report laws on ordinary line questions. -/
abbrev Reports (F : Type) [Fintype F] := Lines F → Draw (Answer F)
variable (ρ : Reports F)

/-- Law obtained by evaluating a sampled report at a given parameter. -/
def localLaw (w : Lines F) (t : F) := (ρ w).map (readAt t)
/-- Conditional readout law for a line through a point. -/
def nearby (x : V F) (s : V F × F) := localLaw ρ (through x s) s.2
/-- Mean readout law over the lines through a given point. -/
def pointLaw (x : V F) := (Dirs).bind (nearby ρ x)
/-- Squared mass of the conditional readout law. -/
def pay (x : V F) (s : V F × F) := mass (nearby ρ x s).w
/-- Squared distance from that law to its point mean. -/
def price (x : V F) (s : V F × F) := Grove.Decode.dist (nearby ρ x s).w (pointLaw ρ x).w

/-- W, v and α in the weighted collision estimate. -/
def rawLoss := 1 - (Pts).E fun x => (Dirs).E (pay ρ x)
/-- Mean squared variation over raw line choices at a point. -/
def change := (Pts).E fun x => (Dirs).E (price ρ x)
/-- Mean collision loss of the point laws. -/
def loss := 1 - (Pts).E fun x => mass (pointLaw ρ x).w
/-- Raw collision loss plus the directional change price. -/
def tariff := rawLoss ρ + 433/100*change ρ
/-- Mean readout mass assigned to a point prediction. -/
def hit (g : V F → F) := (Pts).E fun x => (pointLaw ρ x).w (g x)
/-- Split the point loss into raw loss and directional change. -/
lemma loss_eq : loss ρ = rawLoss ρ + change ρ := by
  have k (x : V F) : (Dirs).E (price ρ x) =
      (Dirs).E (pay ρ x) - mass (pointLaw ρ x).w := by
    unfold price pay
    simp only [Grove.Decode.dist,mass,Draw.sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => dist_moment (Dirs) (fun s => (nearby ρ x s).w i)
  simp only [loss,rawLoss,change,k,Draw.sub]
  ring

/-- The charged raw loss covers the point collision loss. -/
lemma loss_le : loss ρ ≤ tariff ρ := by
  have v : 0 ≤ change ρ :=
    (Pts).nn fun _ => (Dirs).nn fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [loss_eq,tariff]
  linarith only [v]

end

/-! Correlation of point and raw line profiles. -/
section
variable (q : Fintype.card F = 2^18)

include q

/-- Bound covariance of scalar raw point and line functions (sec:directions). -/
lemma mixed_cov (u : V F → ℝ) (g : Lines F → ℝ) :
    2*((Lns).E (fun w => (Par).E fun t => u (run w t)*g w) - (Pts).E u * (Lns).E g) ≤
      radius * (Moving.variance (Pts) u + Moving.variance (Lns) g) := by
  let f (w : Lines F) := (Par).E fun t => u (run w t)
  have j : (Lns).E f = (Pts).E u := points (F:=F) u
  have b : Moving.variance (Lns) f ≤ radius^2*Moving.variance (Pts) u := by
    rw [Moving.variance,j,show (Lns).E (fun w => (f w)^2) = _ from along_second q u,
      add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num [W.s₀]) rad_ok.2)
      (variance_pos _ _)
  have i : radius⁻¹*Moving.variance (Lns) f ≤ radius*Moving.variance (Pts) u := by
    rw [inv_mul_le_iff₀ rad_ok.1,← mul_assoc,← pow_two]
    exact b
  have k := Curve.young (Lns) g f rad_ok.1
  rw [j] at k
  have z := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by norm_num : (0:ℝ) ≤ 2)).trans k
  simp only [Draw.scale']
  simp only [f,mul_comm (g _)] at z
  linarith only [z,i]

/-- Extend the raw incidence bound to vector profiles (sec:directions). -/
theorem coarse (u : V F → B → ℝ) (g : Lines F → B → ℝ) :
    2*((Lns).E (fun w => (Par).E fun t => Grove.Decode.inner (u (run w t)) (g w)) -
      Grove.Decode.inner (meanV (Pts) u) (meanV (Lns) g)) ≤
    radius * (fluct (Pts) u + fluct (Lns) g) := by
  have k := sum_le_sum (s:=univ) fun i _ =>
    mixed_cov q (fun x => u x i) (fun w => g w i)
  simp only [Moving.variance,← Finset.mul_sum,sum_sub_distrib,sum_add_distrib] at k
  simp only [Grove.Decode.inner,fluct,meanV,mass,Draw.sum]
  exact k

end

/-! Fine covariance and total variation for the rank profiles (sec:directions). -/
section

/-- Weight in the within-line covariance estimate for raw reports. -/
def slack : ℝ := 7/100
/-- The raw covariance weight is positive. -/
lemma slack_ok : 0 < slack := by norm_num [slack]
/-- Separate one scalar cross term with the chosen quadratic weights. -/
lemma young_one (x y z u : ℝ) :
    2*(x*y-x*z) ≤ 2*(u*y-u*z) + slack*(x-u)^2 + slack⁻¹*(y-z)^2 := by
  apply le_of_mul_le_mul_left _ slack_ok
  rw [mul_add,← mul_assoc slack slack⁻¹,mul_inv_cancel₀ slack_ok.ne']
  linarith only [sq_nonneg (slack*(x-u)-(y-z))]

/-- Sum the weighted estimate over all profile components. -/
lemma young_sum (x y z u : A → ℝ) :
    2*(Grove.Decode.inner x y-Grove.Decode.inner x z) ≤
      2*(Grove.Decode.inner u y-Grove.Decode.inner u z) +
      slack*Grove.Decode.dist x u + slack⁻¹*Grove.Decode.dist y z := by
  have k := sum_le_sum (s:=univ) fun i _ => young_one (x i) (y i) (z i) (u i)
  simp only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib] at k
  exact k

/-- Control the inner product change on one line by both variances. -/
theorem fine_line (p : Draw B) (x y : B → A → ℝ) (u : A → ℝ) :
    2*(p.E (fun i => Grove.Decode.inner (x i) (y i)) -
      p.E (fun i => Grove.Decode.inner (x i) (meanV p y))) ≤
      slack*p.E (fun i => Grove.Decode.dist (x i) u) + slack⁻¹*fluct p y := by
  have k := p.mono fun i => young_sum (x i) (y i) (meanV p y) u
  rw [p.scale,p.sub,p.add,p.add,p.scale,p.sub,inner_avg,p.const,sub_self,mul_zero,
    zero_add,p.scale,p.scale,avg_dist] at k
  exact k

variable (u : V F → B → ℝ) (p : Lines F → F → B → ℝ)

/-- Mean profile along a raw line. -/
def groupMean (w : Lines F) := meanV (Par) (p w)
/-- Mean pairing of point and observed profiles. -/
def jointMean := (Lns).E fun w => (Par).E fun t => Grove.Decode.inner (u (run w t)) (p w t)
/-- Mean of the line profiles. -/
def overall := meanV (Lns) (groupMean p)
/-- Covariance of point and observed profiles. -/
def cov := jointMean u p - Grove.Decode.inner (meanV (Pts) u) (overall p)
/-- Sum of the point and line profile fluctuations. -/
def totalVar := fluct (Pts) u + fluct (Lns) (groupMean p)
/-- Mean within-line fluctuation. -/
def internalVar := (Lns).E fun w => fluct (Par) (p w)

/-- Bound the part of the covariance due to within-line changes. -/
lemma fine :
    2*(jointMean u p - (Lns).E fun w =>
        (Par).E fun t => Grove.Decode.inner (u (run w t)) (groupMean p w)) ≤
    slack*fluct (Pts) u + slack⁻¹*internalVar p := by
  have k := (Lns).mono fun w => fine_line (Par) (fun t => u (run w t)) (p w) (meanV (Pts) u)
  rw [Draw.scale,Draw.sub,Draw.add,Draw.scale,Draw.scale,
    points (F:=F) (fun x => Grove.Decode.dist (u x) (meanV (Pts) u)),avg_dist] at k
  exact k

/-- Combine the two covariance contributions at the raw incidence rates. -/
theorem cov_upper (q : Fintype.card F = 2^18) :
    2*cov u p ≤ (radius+slack)*totalVar u p + slack⁻¹*internalVar p := by
  have k := fine u p
  have h := coarse q u (groupMean p)
  have i := mul_nonneg slack_ok.le (fluct_pos (Lns) (groupMean p))
  unfold cov totalVar overall
  linarith only [k,h,i]

/-- Mean squared distance of the incident profiles. -/
def jointDist := (Lns).E fun w => (Par).E fun t => Grove.Decode.dist (u (run w t)) (p w t)
/-- Average squared mass of the observed profiles. -/
def secondMoment := (Lns).E fun w => (Par).E fun t => mass (p w t)

/-- Express mean squared distance using the second moments and pairing. -/
lemma joint_dist_eq :
    jointDist u p = (Pts).E (fun x => mass (u x))+secondMoment p-2*jointMean u p := by
  simp only [jointDist,Grove.Decode.dist_eq,Draw.sub,Draw.add,Draw.scale,
    points (F:=F) (fun x => mass (u x))]
  rfl

/-- Averaging over line parameters can only reduce the second moment. -/
lemma group_mass :
    (Lns).E (fun w => mass (groupMean p w)) ≤ secondMoment p :=
  (Lns).mono fun w => avg_mass (Par) (p w)

/-- Use the joint distance to lower bound the covariance. -/
lemma cov_lower : totalVar u p - 2*cov u p ≤ jointDist u p := by
  have i := dist_pos (meanV (Pts) u) (overall p)
  rw [Grove.Decode.dist_eq] at i
  rw [joint_dist_eq]
  unfold totalVar fluct cov
  change _ + (_ - mass (overall p)) - _ ≤ _
  linarith only [group_mass p,i]

end

/-! Concrete variables for 153 coordinates and 460 letters (sec:directions). -/
section
variable (ρ : Reports F)

/-- Common padded alphabet for raw scalars and polynomial reports. -/
abbrev Alphabet (F : Type) := F ⊕ Answer F

/-- Distinct raw polynomials have the required small collision probability. -/
lemma small_collision (q : Fintype.card F = 2^18) :
    HS.Collision (Par) readAt Grove.Raw.err := by
  have k := Wire.collision (F:=F) 459
  rw [q,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num] at k
  exact fun a b e => (k a b e).trans (by norm_num [Grove.Raw.err])

/-- Most probable scalar of the raw point law. -/
def mode (x : V F) := champion (pointLaw ρ x).w
/-- Sorted padded raw point distribution. -/
def U (x : V F) := down (left (Answer F) (pointLaw ρ x).w)
/-- Sorted padded observation of a raw line report. -/
def P (w : Lines F) := Grove.Decode.profile readAt (ρ w)
/-- Overall mean profile of the observed reports. -/
def Z := overall (P ρ)
/-- Excess collision mass from evaluating one line report. -/
def D (w : Lines F) := delta (Par) readAt (ρ w)
/-- Mean rank profile for one raw line. -/
def R (w : Lines F) := groupMean (P ρ) w
/-- Difference of the two leading ranks. -/
def bs (w : Lines F) := spread (R ρ w)
/-- Probability mass outside the two leading ranks. -/
def ls (w : Lines F) := rest (R ρ w)
/-- Centered agreement with the point modes including the rest term. -/
def ws (w : Lines F) := signedHit (Par) readAt (mode ρ ∘ run w) (ρ w)
/-- Centered best agreement with the modes on a raw line. -/
def ss (w : Lines F) := affinity (Par) readAt (mode ρ ∘ run w)

/-- The line rank profile is a decreasing probability vector. -/
lemma r_shape (w : Lines F) : Shape (R ρ w) := row_shape (Par) readAt (ρ w)

/-- The mean profile is a decreasing probability vector. -/
lemma z_shape : Shape (Z ρ) := shape_mean (Lns) (r_shape ρ)

/-- The collision excess is nonnegative. -/
lemma d_pos (w : Lines F) : 0 ≤ D ρ w :=
  (Par).nn fun t => excess_pos (ρ w) (readAt t)

/-- Exchange a point-conditioned sample for a uniform raw line and parameter. -/
lemma rotate (g : Lines F → F → ℝ) :
    (Pts).E (fun x => (Dirs).E (fun d => g (through x d) d.2)) =
      (Lns).E (fun w => (Par).E fun t => g w t) :=
  incident (fun _ w t => g w t)
/-- Sorting the observed report law preserves squared mass. -/
lemma P_mass (w : Lines F) (t : F) : mass (P ρ w t) = mass (localLaw ρ w t).w := by
  unfold P Grove.Decode.profile
  rw [down_mass,left_mass]
  rfl

/-- Sorting the point law preserves squared mass. -/
lemma U_mass (x : V F) : mass (U ρ x) = mass (pointLaw ρ x).w := by
  rw [U,down_mass,left_mass]

/-- Raw loss is one minus the observation second moment. -/
lemma raw_moment : rawLoss ρ = 1-secondMoment (P ρ) := by
  have k := rotate fun w t => mass (localLaw ρ w t).w
  simp only [rawLoss,secondMoment,P_mass]
  exact congrArg (fun z => 1-z) k

/-- Raw loss is nonnegative. -/
lemma raw_nn : 0 ≤ rawLoss ρ := by
  apply sub_nonneg.mpr
  refine le_trans ((Pts).mono ?_) ((Pts).const 1).le
  intro x
  exact ((Dirs).mono (fun s => mass_cap (nearby ρ x s))).trans ((Dirs).const 1).le

/-- The directional change is nonnegative. -/
lemma change_nn : 0 ≤ change ρ := (Pts).nn fun _ => (Dirs).nn fun _ => Grove.Decode.dist_pos _ _

/-- Express the charged loss by point and report moments. -/
lemma tariff_moment :
    tariff ρ = 1-secondMoment (P ρ) +
      gamma*(secondMoment (P ρ) - (Pts).E (fun x => mass (U ρ x))) := by
  have k := loss_eq ρ
  rw [loss,raw_moment] at k
  simp only [tariff,raw_moment,U_mass,gamma]
  linarith only [k]

/-- Express the collision excess using the difference of squared masses. -/
lemma D_eq (w : Lines F) :
    D ρ w = (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w := by
  unfold D delta extra
  rw [Draw.sub,Draw.const]
  simp only [P_mass]
  rfl

end

/-! Covariance and collision costs at fee two thirds of theta (sec:directions). -/
section

/-- Raw score threshold set to two thirds of the terminal weight. -/
def fee : ℝ := 2*θ/3
variable {b a c G d t w s l x y z e r u v : ℝ}

/-- Derive the rank comparison at the lower raw threshold. -/
lemma rank_main (hw : 1-x+gamma*(x-y) ≤ fee) (hy : y ≤ u+c)
    (hu : u ≤ z-b*(b-w)/2) (hz : 2*z ≤ 1+b^2-(1+b)*l)
    (hx : 2*x ≥ 2*z+(r-b^2)+(t-l^2)) :
    1-2*fee ≤ main b l w r t+2*gamma*c := by
  unfold main diff gamma
  unfold gamma at hw
  linarith only [hw,hy,hu,hz,hx]

/-- The raw rank and covariance allowances contradict the threshold inequality. -/
lemma incompatible (p : 1-2*fee ≤ x+2*gamma*c) (q : 2*gamma*c ≤ 5/100)
    (k : x < 24/100) : False := by
  unfold fee θ at p
  linarith only [p,q,k]

/-- Pay for the covariance term at the raw collision rate. -/
lemma cov_price (hr : r-2*c ≤ v) (hw : w+gamma*v ≤ fee) (pw : 0 ≤ v)
    (hδ : (1-Grove.Raw.err)*e ≤ Grove.Raw.err*w)
    (bound : 2*c ≤ (radius+slack)*r + slack⁻¹*e) :
    2*gamma*c ≤ 5/100 := by
  rw [show slack⁻¹ = 100/7 by norm_num [slack]] at bound
  simp only [fee,θ,gamma,radius,slack,Grove.Raw.err] at hw hδ bound ⊢
  linarith only [hw,hδ,bound,hr,pw]

/-- Bound the root collision correction for raw reports. -/
lemma root_price (p : Draw A) (f : A → ℝ) (pos : ∀ i, 0 ≤ f i)
    (hw : w ≤ fee) (hδ : (1-Grove.Raw.err)*p.E f ≤ Grove.Raw.err*w) :
    p.E (fun i => Grove.Raw.err + 2*√(f i)) ≤ 51/1000 := by
  have u := p.nn fun i => sq_nonneg (√(f i)-243/10000)
  simp only [sub_sq,Real.sq_sqrt (pos _),p.sub,p.add,p.scale',p.scale,p.const] at u
  rw [p.add,p.const,p.scale]
  simp only [fee,θ,Grove.Raw.err] at hw hδ ⊢
  linarith only [u,hw,hδ]

end

/-! Rearrangement, average head difference and Jensen inequalities (sec:directions). -/
section
variable (ρ : Reports F)

/-- The top rank gives the observation probability of the chosen point mode. -/
lemma point_head (x : V F) :
    U ρ x (one (Alphabet F)) = (Dirs).E (fun s => (nearby ρ x s).w (mode ρ x)) := by
  rw [U,padded_top]
  rfl

/-- Average the leading point rank by line agreement with the modes. -/
lemma agree_mean : meanV (Pts) (U ρ) (one (Alphabet F)) =
    (Lns).E (fun w => home (Par) readAt (mode ρ ∘ run w) (ρ w)) := by
  have k := incident (fun x w t => (localLaw ρ w t).w (mode ρ x))
  simp only [meanV,point_head]
  exact k

/-- Express the difference of leading means by gap and centered agreement. -/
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

/-- Padding commutes with the raw conditional mean. -/
lemma padded_mean (x : V F) : left (Answer F) (pointLaw ρ x).w =
    meanV (Dirs) (fun s => left (Answer F) (nearby ρ x s).w) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr _ => exact ((Dirs).const 0).symm

/-- Compare the sorted point law with the conditional rank vectors. -/
lemma point_major (x : V F) (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    Grove.Decode.inner (U ρ x) z ≤
    (Dirs).E fun s => Grove.Decode.inner (P ρ (through x s) s.2) z := by
  rw [U,padded_mean]
  exact major (Dirs) _ z h

/-- Test the sorted comparison with the point ranks themselves. -/
lemma point_joint (x : V F) :
    mass (U ρ x) ≤
    (Dirs).E fun s => Grove.Decode.inner (U ρ x) (P ρ (through x s) s.2) := by
  have k := (Dirs).mono fun s => down_inner (left (Answer F) (pointLaw ρ x).w)
    (left (Answer F) (nearby ρ x s).w)
  simp only [left_inner] at k
  rw [inner_avg] at k
  change Grove.Decode.inner (pointLaw ρ x).w (pointLaw ρ x).w ≤ _ at k
  rw [inner_self] at k
  rw [U_mass]
  exact k

/-- The joint pairing covers the mean squared point mass. -/
lemma joint_ge : (Pts).E (fun x => mass (U ρ x)) ≤ jointMean (U ρ) (P ρ) := by
  have k := incident fun x w t => Grove.Decode.inner (U ρ x) (P ρ w t)
  exact ((Pts).mono (point_joint ρ)).trans k.le

/-- Average the rearrangement comparison over all raw points. -/
lemma global_major (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    Grove.Decode.inner (meanV (Pts) (U ρ)) z ≤ Grove.Decode.inner (Z ρ) z := by
  have k := (Pts).mono fun x => point_major ρ x z h
  rw [avg_inner,rotate (fun w t => Grove.Decode.inner (P ρ w t) z)] at k
  simp only [avg_inner] at k
  exact k

/-- Keep the leading rank correction in the mean pairing. -/
lemma rank_cap :
    Grove.Decode.inner (meanV (Pts) (U ρ)) (Z ρ) ≤ mass (Z ρ) -
      spread (Z ρ)*(spread (Z ρ)-(Lns).E (ws ρ))/2 := by
  rw [← head_diff]
  have k := flat_bound _ _ (global_major ρ _ (flat_desc _ (z_shape ρ)))
  linarith only [k]

/-- Retain the first two profile variances in the second moment bound. -/
lemma rank_jensen :
    2*secondMoment (P ρ) ≥ 2*mass (Z ρ) +
    ((Lns).E (fun w => (bs ρ w)^2) - (spread (Z ρ))^2) +
    ((Lns).E (fun w => (ls ρ w)^2) - (rest (Z ρ))^2) :=
  (moment_pair (Lns) (R ρ)).trans
    (mul_le_mul_of_nonneg_left (group_mass (P ρ)) (by norm_num))

/-! Padded report collision and covariance budget (sec:directions). -/

/-- Bound the observed collision excess using the raw degree estimate. -/
lemma d_bound (q : Fintype.card F = 2^18) :
    (1-Grove.Raw.err)*(Lns).E (D ρ) ≤ Grove.Raw.err*rawLoss ρ := by
  have k (w : Lines F) : (1-Grove.Raw.err)*D ρ w ≤
      Grove.Raw.err*(1-(Par).E (fun t => mass (P ρ w t))) := by
    have e : (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w ≤
        Grove.Raw.err*(1-mass (ρ w).w) := by
      simp only [P_mass]
      exact random_excess (ρ w) (Par) readAt (small_collision q)
    rw [D_eq]
    linarith only [e]
  have i := (Lns).mono k
  rw [Draw.scale,Draw.scale,Draw.sub,Draw.const] at i
  rw [raw_moment]
  exact i

/-- Charge the within-line profile variation to excess collisions. -/
lemma internal_le : internalVar (P ρ) ≤ (Lns).E (D ρ) := by
  refine (Lns).mono fun w => ?_
  rw [D_eq]
  exact sub_le_sub_left (random_sorted (ρ w) (Par) readAt) _

/-- Reversing the two vectors preserves squared distance. -/
lemma reverse_dist (f g : A → ℝ) : Grove.Decode.dist f g = Grove.Decode.dist g f := by
  rw [Grove.Decode.dist_eq,Grove.Decode.dist_eq,inner_flip,add_comm (mass f)]

/-- The mean distance of incident profiles is bounded by raw directional change. -/
lemma dist_le : jointDist (U ρ) (P ρ) ≤ change ρ := by
  have i := incident (fun x w t => Grove.Decode.dist (pointLaw ρ x).w (localLaw ρ w t).w)
  unfold change price nearby
  simp only [reverse_dist (pointLaw ρ _).w] at i
  rw [i]
  refine (Lns).mono fun w => (Par).mono fun t => ?_
  refine le_trans (down_contract (left (Answer F) (pointLaw ρ (run w t)).w)
    (left (Answer F) (localLaw ρ w t).w)) ?_
  rw [left_dist,reverse_dist]

variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee)
include q h

/-- Verify the final covariance budget for the raw report law. -/
theorem cov_paid :
    2*gamma*cov (U ρ) (P ρ) ≤ 5/100 := by
  refine cov_price ((cov_lower _ _).trans (dist_le ρ)) h (change_nn ρ) (d_bound ρ q) ?_
  exact (cov_upper _ _ q).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (internal_le ρ) (inv_nonneg.mpr slack_ok.le)))

end

/-! Subtract the local collision penalty before applying the signed rank bound. -/
section

/-- Use the signed inequality after removing the local collision allowance (sec:directions). -/
lemma adjusted (p : Draw A) (b l w s e : A → ℝ)
    (bp : ∀ i, 0 ≤ b i) (lp : ∀ i, 0 ≤ l i) (ep : ∀ i, 0 ≤ e i)
    (lp' : ∀ i, l i ≤ 1-b i) (sp : ∀ i, s i ≤ 1)
    (k : ∀ i, w i ≤ b i*s i+e i) (g : ∀ i, w i ≤ s i+l i)
    (he : p.E e ≤ 51/1000) (hs : p.E s ≤ Grove.Decode.limit) : signedMean p b l w < 24/100 := by
  have h := average_signed p b l (fun i => w i-e i) s (fun _ => 0) bp lp
    (fun _ => le_rfl) lp' sp (fun i => by linarith only [k i])
    (fun i => by linarith only [g i,ep i]) (by rw [p.const]; norm_num) hs
  have c : p.E b ≤ 1 :=
    (p.mono (fun i => show b i ≤ 1 by linarith only [lp i,lp' i])).trans (p.const 1).le
  unfold signedMean main gamma at h ⊢
  rw [p.sub] at h
  linarith only [h,he,mul_le_mul_of_nonneg_right c (p.nn ep)]

variable (ρ : Reports F)

variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee)
include q h

/-- At low affinity the mean raw signed statistic is less than 0.24 (sec:directions). -/
theorem signed_small (k : (Lns).E (ss ρ) ≤ Grove.Decode.limit) :
    signedMean (Lns) (bs ρ) (ls ρ) (ws ρ) < 24/100 := by
  have w : rawLoss ρ ≤ fee := (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 433/100) (change_nn ρ))).trans h
  refine adjusted _ _ _ _ _ _ (fun i => (r_shape ρ i).bp)
    (fun i => (r_shape ρ i).lp) (fun i => add_nonneg
      (by norm_num [Grove.Raw.err] : 0 ≤ Grove.Raw.err)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sqrt_nonneg _)))
    (fun i => (r_shape ρ i).lu) ?_ ?_ ?_
    (root_price _ _ (d_pos ρ) w (d_bound ρ q)) k
  · intro i
    unfold ss affinity
    linarith only [best_cap (Par) readAt (mode ρ ∘ run i)]
  · exact fun i => alt2 (Par) readAt (mode ρ ∘ run i) (ρ i)
      (by norm_num [Grove.Raw.err]) (small_collision q)
  · exact fun i => alt1 (Par) readAt (mode ρ ∘ run i) (ρ i)

end

/-! The nearest words to pointwise modes have low mean disagreement. -/
variable (ρ : Reports F)

/-- Derive the signed rank inequality from the raw tariff threshold (sec:directions). -/
theorem rank_ineq (h : tariff ρ ≤ fee) :
    1-2*fee ≤ signedMean (Lns) (bs ρ) (ls ρ) (ws ρ)+2*gamma*cov (U ρ) (P ρ) := by
  rw [tariff_moment] at h
  have i : (Pts).E (fun x => mass (U ρ x)) ≤
      Grove.Decode.inner (meanV (Pts) (U ρ)) (Z ρ)+cov (U ρ) (P ρ) := by
    rw [cov,Z,add_sub_cancel]
    exact joint_ge ρ
  have k := rank_main h i (rank_cap ρ) (shape_mass _ (z_shape ρ)) (rank_jensen ρ)
  have b : spread (Z ρ) = (Lns).E (bs ρ) := spread_mean (Lns) (R ρ)
  have l : rest (Z ρ) = (Lns).E (ls ρ) := rest_mean (Lns) (R ρ)
  rw [b,l] at k
  exact k

/-- The pointwise modes are within .172 mean disagreement of their nearest reports
(sec:directions). -/
theorem modes (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee) :
    (Lns).E (errLine (mode ρ)) < 172/1000 := by
  by_contra! he
  refine incompatible (rank_ineq ρ h) (cov_paid ρ q h) (signed_small ρ q h ?_)
  unfold errLine at he
  rw [Draw.sub,Draw.const] at he
  unfold ss affinity Grove.Decode.limit
  rw [Draw.sub,Draw.scale,Draw.const]
  linarith only [he]

end MIPStar.GapFormal.ScalePrice.Wide
