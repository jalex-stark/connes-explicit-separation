import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.FlagBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! costrank.tex. Correlation of point and raw line profiles. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]
variable (q : Fintype.card F = 2^18)
include q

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

end MIPStar.GapFormal.ScalePrice.Wide
end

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
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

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

end MIPStar.GapFormal.ScalePrice.Wide
end

/-! A last correction of a wrong incoming claim must be at this stage
or later. Scalar consequences of the stagewise comparison estimates.
The induction proceeds from the end of the transcript to the start. -/
namespace MIPStar.Connes.Dinur.HalfGap
open Finset
noncomputable section
set_option maxHeartbeats 2200000

theorem save {b w v r u e z ρ : ℝ} (hb : 0 < b)
    (hw : 0 ≤ w) (hm : b*w < 1)
    (price : w*ρ^2 ≤ (w-v)*(1-b*w))
    (step : r^2 = u^2+e^2) (he : 0 ≤ e) (cover : e ≤ z+ρ*r) :
    v*r^2 ≤ w*u^2+z^2/b := by
  have hk : 0 < 1-b*w := by linarith
  have t : 0 ≤ b*w*(1-b*w) := by positivity
  have e₂ := mul_le_mul_of_nonneg_left (mul_self_le_mul_self he cover) t
  have p := mul_le_mul_of_nonneg_right price (show 0 ≤ b*r^2 by positivity)
  have d := congrArg (fun x : ℝ => b*w*(1-b*w)*x) step
  dsimp only at d
  apply le_of_mul_le_mul_left _ (show 0 < (1-b*w)*b by positivity)
  rw [mul_add ((1-b*w)*b), mul_assoc (1-b*w) b (z^2/b), mul_div_cancel₀ _ hb.ne']
  linarith only [d, p, e₂, sq_nonneg ((1-b*w)*z-b*w*ρ*r)]

end
end MIPStar.Connes.Dinur.HalfGap

/-! Scalar and real Hilbert-space estimates for the last claim, with
the two lines on their own vectors. The incidence, exposure and
decoder bounds, and the resolution by outcomes, are hypotheses of these lemmas
and are supplied where the lemmas are applied. -/
namespace MIPStar.Connes.Dinur.Wake
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem young (x y : ℝ) {a : ℝ} (ha : 0 < a) :
    (x+y)^2 ≤ (1+a)*x^2+(1+1/a)*y^2 := by
  field_simp
  linarith only [sq_nonneg (a*x-y)]

end
end MIPStar.Connes.Dinur.Wake

/-! A weighted endpoint in the comparison with the full measurement.
The bound on the sum of the two squares follows from resolving
the disagreement projection on the two given vectors. -/
namespace MIPStar.Connes.Dinur.Rill
noncomputable section
set_option maxHeartbeats 1000000

theorem weightedParts {b j X B t κ : ℝ} (hB : 0 < B)
    (h : b^2+B*j^2 ≤ X) :
    (κ*b+t*j)^2 ≤ (κ^2+t^2/B)*X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ κ^2+t^2/B))
  field_simp
  linarith only [sq_nonneg (κ*B*j-t*b)]

end
end MIPStar.Connes.Dinur.Rill

/-! Testing the B discrepancy on the diagonal sector and its complement.
All vectors use the real inner product after taking a direct sum over
edges, physical orientations and the common data. The actual projective
measurement setup and the comparison marginals are hypotheses. -/
namespace MIPStar.Connes.Dinur.Ridge
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem split (h x y : ℝ) {u : ℝ} (hu : 0 < u) :
    h*x*y ≤ h^2*u*x^2/4 + (1/u)*y^2 := by
  field_simp
  linarith only [sq_nonneg (h*u*x-2*y)]

end
end MIPStar.Connes.Dinur.Ridge

/-! costpacked.tex. Exact hypergeometric tail for each fixed 54-subset. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- Factorial formula for the binomial coefficient in the required range (sec:packed). -/
private def c (n k : ℕ) := Nat.factorial n / (Nat.factorial k * Nat.factorial (n-k))

/-- Accumulate the overlap counts starting at overlap 30 (sec:packed). -/
private def partialCount : ℕ → ℕ
  | 0 => 0
  | i+1 => partialCount i + c 54 (30+i) * c 242 (54-(30+i))

/-- Identify the accumulated count with the sum of binomial products (sec:packed). -/
private lemma expand (n : ℕ) (h : n ≤ 25) :
    (∑ i ∈ range n, Nat.choose 54 (30+i) * Nat.choose 242 (54-(30+i))) = partialCount n := by
  induction n with
  | zero => rw [partialCount,range_zero,sum_empty]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega),partialCount,
      Nat.choose_eq_factorial_div_factorial (by omega : 30+n ≤ 54),
      Nat.choose_eq_factorial_div_factorial (by omega : 54-(30+n) ≤ 242)]
    rfl
set_option maxRecDepth 1500

/-- Recover the exact incidence count from its complement (sec:packed). -/
private lemma balance {n a b : ℕ} (k : a+b=n) (h : 296*b = 242*n) : 296*a=54*n := by omega

end MIPStar.GapFormal.ScalePrice.Incidence
end

/-! costpacked.tex. Incidence choice with the advertised occupancy and overlap. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- The potential bound implies the integer occupancy cap of 87,765,811 (sec:packed). -/
private lemma bound {a : ℕ}
    (h : energy ((a:ℝ)-476237004*p) ≤ 476237004*296) : a ≤ 87765811 := by
  by_contra! hn
  have g : (87765812:ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt hn
  have k : (87765812:ℝ)-476237004*p ≤ max ((a:ℝ)-476237004*p) 0 :=
    (sub_le_sub_right g _).trans (le_max_left _ _)
  have v := (pow_le_pow_left₀ (by norm_num [p]) k 2).trans h
  norm_num [p] at v

end MIPStar.GapFormal.ScalePrice.Incidence
end

/-! costfree.tex. One block with a pivot section. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
    {A B C X Y Z : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
namespace Access
variable (a : Access F A X)

/-- Combine two readouts and sections on a product (sec:freegame). -/
def pair (b : Access F B Y) : Access F (A × B) (X × Y) where
  get := a.get.prodMap b.get
  put := a.put.prodMap b.put
  back y := by simp only [LinearMap.prodMap_apply,back]

end Access
end MIPStar.GapFormal.ScalePrice.Feed
end

/-! Scalar argument for the kernel bound. The spectral identities,
integrated inequalities and trace estimates are hypotheses of these lemmas. -/
namespace MIPStar.Connes.Dinur.BrookKernel
set_option maxHeartbeats 1800000
noncomputable section

theorem absorb {a b c u v z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c^2 ≤ 4*a*b) (hz : z^2 ≤ u*v) :
    c*z ≤ a*u+b*v := by
  have h : (c*z)^2 ≤ (a*u+b*v)^2 := by
    linarith only [mul_le_mul hc hz (sq_nonneg z)
      (show 0 ≤ 4*a*b by positivity),sq_nonneg (a*u-b*v)]
  by_contra! h'
  have h0 : 0 ≤ a*u+b*v := by positivity
  have h1 : 0 < c*z+(a*u+b*v) := by linarith only [h',h0]
  linarith only [h,mul_pos (sub_pos.mpr h') h1]

end
end MIPStar.Connes.Dinur.BrookKernel

/-! Paying the four terms in the same quadratic form.
The scalar loss and entropy bounds are hypotheses of these lemmas. -/
namespace MIPStar.Connes.Dinur.Firth
noncomputable section
set_option maxHeartbeats 1800000

theorem merge {x y a b p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : x^2 ≤ a*p) (hy : y^2 ≤ b*q) :
    (x+y)^2 ≤ (a+b)*(p+q) := by
  -- Here the swapped product in the cross term uses q as u, b as v.
  have h' := BrookKernel.absorb ha hp hq hb
    (show (2*x)^2 ≤ 4*a*p by linarith only [hx])
    (show y^2 ≤ q*b by linarith only [hy])
  linarith only [hx,hy,h']

theorem onCircle {a b r t u l g v w z : ℝ}
    (hab : a^2+b^2=1) (ht : 0 ≤ z-(t+u+v+w+l*g^2)) (hl : l ≤ z)
    (hz : (l*g)^2 ≤ (z-(t+u+v+w+l*g^2))*(z-l)) :
    (r+t*a^2)+(u*a^2+l*(b+g*a)^2)+v*a^2+w*a^2 ≤ r+z := by
  have h := BrookKernel.absorb ht (sub_nonneg.mpr hl) (sq_nonneg a)
    (sq_nonneg b)
    (show (2*l*g)^2 ≤ 4*(z-(t+u+v+w+l*g^2))*(z-l) by linarith only [hz])
    (show (a*b)^2 ≤ a^2*b^2 by rw [mul_pow])
  linarith only [h,congrArg (fun x : ℝ => z*x) hab]

theorem aPrice {d m n r a t p : ℝ}
    (hd : 0 < d) (ht : r=t*d)
    (h : m^2+d*n^2 ≤ r*p) :
    (m+a*n)^2 ≤ (r+t*a^2)*p := by
  have h₁ := Rill.weightedParts (κ:=1) (t:=a) hd h
  simp only [one_mul,one_pow] at h₁
  refine h₁.trans (le_of_eq ?_)
  rw [ht]
  field_simp

theorem linePrice {d k m n a b u l p : ℝ}
    (hd : 0 < d) (hk : 0 < k)
    (hl : u=2*l*d)
    (h : m^2+d*n^2/2 ≤ u*p/(4*k^2)) :
    (2*k*a*m+k*b*n)^2 ≤ (u*a^2+l*b^2)*p := by
  have h0 : m^2+(d/2)*n^2 ≤ u*p/(4*k^2) := by linarith only [h]
  refine (Rill.weightedParts (κ:=2*k*a) (t:=k*b) (by positivity) h0).trans
    (le_of_eq ?_)
  rw [hl]
  field_simp
  ring

theorem pay {x y z w a b c d p q t u m K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hx : x^2 ≤ a*p) (hy : y^2 ≤ b*q)
    (hz : z^2 ≤ c*t) (hw : w^2 ≤ d*u)
    (hm : 0 ≤ m) (he : m ≤ x+y+z+w)
    (hK : a+b+c+d ≤ K) : m^2 ≤ K*(p+q+t+u) := by
  have h₁ := merge ha hb hp hq hx hy
  have h₂ := merge (add_nonneg ha hb) hc (add_nonneg hp hq) ht h₁ hz
  have h₃ := merge (by positivity) hd (by positivity) hu h₂ hw
  have h₄ := mul_self_le_mul_self hm he
  linarith only [h₄,h₃,mul_le_mul_of_nonneg_right hK
    (show 0 ≤ p+q+t+u by positivity)]

end
end MIPStar.Connes.Dinur.Firth

/-! Scalar steps for the first successor. The exposure
hypothesis below is on unnormalized masses, before division by the
survival probability. -/
namespace MIPStar.Connes.Dinur.Cairn
open Real Finset
noncomputable section
set_option maxHeartbeats 2200000

/-- The check-free part of the pilot table controls a change of sign
between the two sides. The four inputs are signed mean coordinates. -/
theorem opposite (l f u p : ℝ) :
    27136 * (22950*l^2 + 17901*f^2 + 17901*u^2 + 6784*p^2) ≤
      410827950*(l+f)^2 + 821655900*(l+u)^2 + 622771200*(l+p)^2 +
      485761536*(f+p)^2 + 485761536*(u+p)^2 + 2*846305577*u^2 +
      2*184090624*p^2 := by
  linarith only [sq_nonneg (l+1/3*f+2/3*u+27136/53703*p),
    sq_nonneg (f-u+454528/447525*p), sq_nonneg (u+379904/1843803*p), sq_nonneg p]

private theorem loss {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p-q ≤ p*(-log q - -log p) := by
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub p (q/p),mul_div_cancel₀ _ hp.ne'] at t
  linarith only [t]

theorem move {p q d z : ℝ} (hp : 1/2 ≤ p) (hq : 0 < q) (hz : 0 < z)
    (cost : 0.99999*p ≤ 8690*(p-q+d+1/262144^3+1/262144^4))
    (entropy : z*d ≤ 2*(-p*log p)) :
    (z-2)*(-log p)+z/8691 ≤ z*(-log q) := by
  have hp' : 0 < p := by linarith
  have h : p/8691 ≤ p*(-log q - -log p) + d := by
    linarith only [cost,hp,loss hp' hq]
  apply le_of_mul_le_mul_left _ hp'
  linarith only [mul_le_mul_of_nonneg_left h hz.le, entropy]

end
end MIPStar.Connes.Dinur.Cairn

/-! First product before the partial-position power. -/
namespace MIPStar.Connes.Dinur.HalfGap
open Real Finset
noncomputable section
set_option maxHeartbeats 2200000

def floorLog (j : ℕ) : ℝ := j*(16934-(j:ℝ))/(16933*8691)

theorem half {v : ℕ → ℝ} (start : 0 ≤ v 0)
    (h : ∀ j : ℕ, j < 8467 →
      (16934-j-2 : ℝ)*v j+(16934-j : ℝ)/8691 ≤ (16934-j : ℝ)*v (j+1)) :
    71690089/147164703 ≤ v 8467 := by
  have w : ∀ j, j ≤ 8467 → floorLog j ≤ v j := by
    intro j
    induction j with
    | zero => simpa [floorLog] using fun _ : 0 ≤ (8467:ℕ) => start
    | succ j ih =>
      intro hj
      have t : (j:ℝ) < 8467 := by exact_mod_cast (show j < 8467 by omega)
      have a := mul_le_mul_of_nonneg_left (ih (by omega))
        (show 0 ≤ 16934-(j:ℝ)-2 by linarith)
      unfold floorLog at *
      push_cast
      apply le_of_mul_le_mul_left _ (show 0 < 16934-(j:ℝ) by linarith)
      linarith only [a,h j (by omega)]
  apply le_trans _ (w 8467 le_rfl)
  norm_num [floorLog]

/-- p is the pass probability of a uniform j-subset. Conditional on
the claimed exposure cost and entropy, full success is below .61438. -/
theorem intermediate {p : ℕ → ℝ} (p₀ : p 0 = 1)
    (mono : AntitoneOn p (Set.Iic 16934))
    (test : ∀ j : ℕ, j < 8467 → 1/2 ≤ p j → ∃ d : ℝ,
      0.99999*p j ≤ 8690*(p j-p (j+1)+d+1/262144^3+1/262144^4) ∧
      (16934-j : ℝ)*d ≤ 2*(-p j * log (p j))) :
    p 16934 < 0.61438 := by
  by_contra! bad
  have lo : ∀ j, j ≤ 16934 → 0.61438 ≤ p j :=
    fun j hj => bad.trans (mono (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr le_rfl) hj)
  have h : 71690089/147164703 ≤ -log (p 8467) := by
    apply half (v:=fun j => -log (p j)) (by simp [p₀])
    intro j hj
    have hp : 1/2 ≤ p j := by linarith only [lo j (by omega)]
    have hq : 0 < p (j+1) := by linarith only [lo (j+1) (by omega)]
    have hz : 0 < 16934-(j:ℝ) := by
      have : (j:ℝ) < 8467 := by exact_mod_cast hj
      linarith
    obtain ⟨d,hd,he⟩ := test j hj hp
    exact Cairn.move hp hq hz hd he
  have h₁ := exp_le_exp.mpr (show log (p 8467) ≤ -(71690089/147164703) by linarith)
  rw [exp_log (by linarith only [lo 8467 (by decide)]), exp_neg] at h₁
  have e := sum_le_exp_of_nonneg (x:=71690089/147164703) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  have u : (exp (71690089/147164703))⁻¹ < 0.61438 := by
    rw [inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    linarith only [e]
  exact (h₁.trans_lt u).not_ge (lo 8467 (by decide))

end
end MIPStar.Connes.Dinur.HalfGap
