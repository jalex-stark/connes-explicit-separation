import Connes.GapFormal.RampPrice

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Consequences for
the second moment and for the precise signed test used by the game. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open intervalIntegral

/-- The square instance of eq:scalederivative. The right side is the mixed
moment with the hard projection, scaled by 1/(1-1/t). -/
theorem scale_square (m : Path G Z) (z : Regular Z) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr ((G u)^2)) =
    (∫ u in (0:ℝ)..1, volumeWeight u * (74/69 * tr (Z u * G u))) := by
  have k : Primitive (fun x => (37/69) * x^2) ((74/69:ℝ) • (id : ℝ → ℝ)) := by
    have r := Primitive.cons 1 (37/69) Primitive.nil
    have h : ((74/69:ℝ) • (id : ℝ → ℝ)) = fun x => (37/69)*(↑(1+1:ℕ):ℝ)*x^1 := by
      funext x
      change 74/69*x = _
      norm_num
    rw [h]
    simp only [add_zero] at r
    exact r
  have h : eulerTerm (fun x => (37/69)*x^2) ((74/69:ℝ) • (id : ℝ → ℝ)) =
      (id : ℝ → ℝ)^2 := by
    funext x
    change (74/69*x)*x - powerRatio*(37/69*x^2) = x^2
    norm_num [powerRatio,Bill.t]
    ring
  have a := poly_identity m z k
  simp only [h,softSide,hardSide,map_pow,fc_id,map_smul,Matrix.mul_smul,tr_smul] at a
  exact a

/-- Use the integrated equality of eq:scalederivative for the certified primitive
and an arbitrary integrable weighted lower test. -/
theorem integrate_regular (m : Path G Z) (z : Regular Z) (φ : ℝ → ℝ)
    (c : IntervalIntegrable (fun u => volumeWeight u * φ u) MeasureTheory.volume 0 1)
    (r : ∀ u ∈ Ioo (0:ℝ) 1, φ u ≤ score (G u) - reward (m.pos u)) :
    (∫ u in (0:ℝ)..1, volumeWeight u * φ u) ≤ 0 := by
  have k := scale_certificate
  have cp := (primitive_calculus k.poly).2.1.continuousOn (s := Icc (0:ℝ) 1)
  have e (x) (_ : x ∈ Icc (0:ℝ) 1) := primitive_integral k.poly x
  have h (x) (_ : x ∈ Icc (0:ℝ) 1) :
      eulerTerm prim slopeP x = x*slopeP x - powerRatio*prim x := by
    change slopeP x*x - powerRatio*prim x = _
    rw [mul_comm (slopeP x)]
  obtain ⟨li,vi,_⟩ := scale_terms m z cp e h
  have a : (∫ u in (0:ℝ)..1, softSide m (eulerTerm prim slopeP) u) =
      (∫ u in (0:ℝ)..1, hardSide m slopeP u) := scale_identity m z cp e h
  have b : (∫ u in (0:ℝ)..1, slope m.pos slopeP prim Z u) = 0 := by
    rw [slope_sub m,integral_sub vi li,a,sub_self]
  apply le_trans _ b.le
  have s : IntervalIntegrable (slope m.pos slopeP prim Z) MeasureTheory.volume 0 1 := by
    rw [slope_sub m]
    exact vi.sub li
  refine integral_mono_on_of_le_Ioo zero_le_one c s ?_
  intro u hu
  exact mul_le_mul_of_nonneg_left ((r u hu).trans
    (compare (m.pos u) k (m.le u hu.1.le) (m.hard u)))
    (weight_nn (Ioo_subset_Icc_self hu))

/-! The affine comparison
under the trace at the original four-piece penalty. -/

/-- The sec:scaleprice score is the exact integrated trace of the target
affine test against the hard matrix. -/
lemma price_trace (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (hardSide m priceSlope) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) =
      ∫ u in (0:ℝ)..1, hardSide m priceSlope u := by
  have p : Primitive pricePrimitive priceSlope := by
    have r := price_add Primitive.nil
    change Primitive (pricePrimitive + 0) (priceSlope + 0) at r
    simpa only [add_zero] using r
  have k : eulerTerm pricePrimitive priceSlope = Penalty.quadratic := by
    funext x
    change priceSlope x*x - powerRatio*pricePrimitive x = _
    rw [mul_comm (priceSlope x),price_equation]
  refine ⟨(poly_terms m z p).2,?_⟩
  simpa only [k,softSide,quad_trace] using poly_identity m z p

/-- Monotonicity under the trace requires only a positive hard matrix.
In particular, the two averages in eq:scalederivative need not commute. -/
lemma price_hard (m : Path G Z) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    hardSide m priceSlope u ≤ hardSide m (potentialSlope (retained ∘ affine)) u := by
  apply mul_le_mul_of_nonneg_left _ (weight_nn hu)
  refine HS.bound_right (fc_le (m.pos u) ?_) (m.hard u)
  intro i
  exact slope_price ⟨eig_nonneg (m.pos u) i,spectrum_upper (m.pos u) (m.le u hu.1) i⟩

/-- Apply the explicit identity and the three-piece secant comparison of
sec:scaleprice to both weighted integrals of the actual penalty. -/
theorem secant_trace (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (fun u => volumeWeight u * reward (m.pos u)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) ≤
      ∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u) := by
  obtain ⟨i,k⟩ := price_trace m z
  obtain ⟨a,b,_⟩ := cutoff_terms m z retained_cont.continuousOn
    (by norm_num : (0:ℝ) < 1/4) retained_zero
  refine ⟨a,?_⟩
  rw [k,retained_identity m z]
  exact integral_mono_on zero_le_one i b (price_hard m)

/-! The exact retained
integral lies between the quadratic score and every static estimate. -/

/-- The integrated lower bound of eq:scalederivative, with both linear and
quadratic terms and the actual four-piece penalty in the trace. -/
theorem retained_average (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (fun u => volumeWeight u * reward (m.pos u)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) ≤
      ∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u) := by
  have r : IntervalIntegrable (fun u => volumeWeight u * reward (m.pos u))
      MeasureTheory.volume 0 1 :=
    (cutoff_terms m z retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero).1
  have s := (path_score m).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have c : IntervalIntegrable
      (fun u => volumeWeight u * (score (G u) - reward (m.pos u))) MeasureTheory.volume 0 1 := by
    simp_rw [mul_sub]
    exact s.sub r
  have k := integrate_regular m z (fun u => score (G u) - reward (m.pos u)) c
    (fun _ _ => le_rfl)
  simp_rw [mul_sub] at k
  rw [integral_sub s r] at k
  exact ⟨r,sub_nonpos.mp k⟩

/-- The retained estimate passes to any integrable cost above the same penalty.
This is the application of eq:scalederivative to the actual line scan. -/
theorem retained_cost (m : Path G Z) (z : Regular Z) (ψ : ℝ → ℝ)
    (c : IntervalIntegrable (fun u => volumeWeight u * ψ u) MeasureTheory.volume 0 1)
    (r : ∀ u ∈ Icc (0:ℝ) 1, reward (m.pos u) ≤ ψ u) :
    (∫ u in (0:ℝ)..1, volumeWeight u * (score (G u) - ψ u)) ≤ 0 := by
  obtain ⟨v,k⟩ := secant_trace m z
  simp_rw [mul_sub]
  rw [integral_sub ((path_score m).intervalIntegrable 0 1) c,sub_nonpos]
  exact k.trans (integral_mono_on zero_le_one v c fun u hu =>
    mul_le_mul_of_nonneg_left (r u hu) (weight_nn hu))

end MIPStar.GapFormal.ScalePrice.Grove.Ramp

/-! costscaleprice.tex, sec:scaleprice. Linear operations on the finite quadrature weights. -/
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

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator

variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

namespace Grid

variable (Q : Grid) (f g : ℝ → ℝ)

/-- Quadrature preserves sums. -/
lemma add : Q.avg (fun u => f u + g u) = Q.avg f + Q.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

/-- Quadrature preserves differences. -/
lemma sub : Q.avg (fun u => f u - g u) = Q.avg f - Q.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

/-- A left scalar passes through quadrature. -/
lemma mul (r : ℝ) : Q.avg (fun u => r*f u) = r*Q.avg f := by
  simp only [avg,mul_left_comm r,Finset.mul_sum]

/-- A right scalar passes through quadrature. -/
lemma mul' (r : ℝ) : Q.avg (fun u => f u*r) = Q.avg f*r := by
  simp only [avg,mul_assoc,Finset.sum_mul]

/-- Exchange quadrature and a finite sum. -/
lemma sum (h : ℝ → A → ℝ) :
    Q.avg (fun u => ∑ a, h u a) = ∑ a, Q.avg (fun u => h u a) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]

/-- Exchange quadrature and an expectation. -/
lemma draw (p : Draw A) (h : ℝ → A → ℝ) :
    Q.avg (fun u => p.E (h u)) = p.E (fun a => Q.avg fun u => h u a) := by
  simp only [Draw.E,Q.sum,Q.mul]

/-- Positive quadrature weights preserve order. -/
lemma mono {f g : ℝ → ℝ} (h : ∀ u, f u ≤ g u) : Q.avg f ≤ Q.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (Q.pos i)

/-- Quadrature of a nonnegative function is nonnegative. -/
lemma nonneg {f : ℝ → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ Q.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Q.pos i) (h _)

/-- Pointwise equality suffices for equal quadrature values. -/
lemma cong {f g : ℝ → ℝ} (h : ∀ u, f u = g u) : Q.avg f = Q.avg g := by rw [funext h]

omit [DecidableEq ι] in
/-- Move the trace outside the weighted matrix sum. -/
lemma trace (T : ℝ → Op ι) : Q.avg (fun u => tr (T u)) =
    tr (∑ j, Q.w j • T (Q.node j)) := by simp only [avg,tr_sum,tr_smul]

end Grid

/-! costscaleprice.tex. Actual law of the scalar line readout (sec:scaleprice). -/
section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee

variable {X : Op ι} (h : 0 ≤ X)

/-- Cutoff at the block diagonal part of X. -/
def test (P : Projectors F ι) := J (pinch_pos P h)

/-- Average the cutoff over the private lines through a point. -/
def atPoint (x : Point F) := bary (S.lines x) fun l => test h (S.P x l)

/-- The matrix G in the scale comparison. -/
def total := bary (Pts) (atPoint S h)

/-- Index all pinched spectra by point, line and eigenvector. -/
def spectra (i : Point F × Line F × ι) :=
  eig (pinch_pos (S.P i.1 i.2.1) h) i.2.2

/-- The two conditional means at the actual scan also have integrable hard tests
in eq:scalederivative. The same choices witness both claims. -/
theorem path_total_regular : ∃ Z, Path (total S h) Z ∧ Regular Z := by
  let p := fun x l => pinch_pos (S.P x l) h
  refine ⟨_,bary_path (Pts) (fun x => bary_path (S.lines x) fun l => path_J (p x l)),?_⟩
  exact regular_bary (Pts) fun x => regular_bary (S.lines x) fun l => regular_hard (p x l)

/-- The full mean cutoff has a path with the required correction. -/
theorem path_total : ∃ Z, Path (total S h) Z :=
  ⟨_,bary_path (Pts) fun x => bary_path (S.lines x) fun l =>
    path_J (pinch_pos (S.P x l) h)⟩

omit [Nonempty F] in
/-- Restrict a common exact rule to one pinched spectrum. -/
lemma test_fits {Q : Grid} (k : Fits Q (spectra S h)) (x : Point F) (l : Line F) :
    Fits Q (eig (pinch_pos (S.P x l) h)) :=
  k.sub (fun i => (x,l,i))

/-- Convert the static estimate into a simultaneous quadrature comparison. -/
theorem from_static {K : Op ι} (s : Static S K) :
    ∃ Q : Grid, Fits Q (spectra S h) ∧
      Q.avg (fun u => score (total S h u)) ≤
      Q.avg (fun u => digest S (priceOp S K) (total S h u)) := by
  obtain ⟨Z,k,hz⟩ := path_total_regular S h
  let φ := fun u => score (total S h u) - digest S (priceOp S K) (total S h u)
  have c : Continuous (fun u => volumeWeight u * φ u) := by
    simp_rw [φ,mul_sub]
    exact (path_score k).sub (path_digest S k _)
  have e : (∫ u in (0:ℝ)..1, volumeWeight u * φ u) ≤ 0 :=
    retained_cost k hz (fun u => digest S (priceOp S K) (total S h u))
      ((path_digest S k _).intervalIntegrable 0 1)
      (fun u a => s _ (k.pos u) (k.le u a.1))
  obtain ⟨Q,m,j⟩ := exact_grid (spectra S h) φ (fun i => eig_nonneg _ _) c
  refine ⟨Q,m,sub_nonpos.mp ?_⟩
  rw [← Grid.sub]
  exact j.le.trans e

end

/-! Matrix moments from the common finite rule in costscaleprice.tex (sec:scaleprice). -/
section
variable {X : Op ι} (a : 0 ≤ X)
variable {Q : Grid}

/-- The operator first moment is a multiple of the input square. -/
lemma first_op (b : Fits Q (eig a)) :
    (∑ j, Q.w j • J a (Q.node j)) = (37/32:ℝ) • X^2 := by
  have l : (∑ j, Q.w j • (fun i => cut (eig a i) (Q.node j))) =
      (37/32:ℝ) • (eig a)^2 := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    exact b.mass i
  unfold J
  simp_rw [← map_smul]
  rw [← map_sum,l,map_smul,map_pow,act_eig]

/-- The operator second moment is a multiple of the input square. -/
lemma second_op (b : Fits Q (eig a)) :
    (∑ j, Q.w j • (J a (Q.node j))^2) = (74/69:ℝ) • X^2 := by
  have l : (∑ j, Q.w j • (fun i => cut (eig a i) (Q.node j))^2) =
      (74/69:ℝ) • (eig a)^2 := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    exact b.square i
  unfold J
  simp_rw [← map_pow,← map_smul]
  rw [← map_sum,l,map_smul,map_pow,act_eig]

/-- Take the trace of the first moment identity. -/
lemma trace_first (b : Fits Q (eig a)) :
    Q.avg (fun u => tr (J a u)) = 37/32 * tr (X^2) := by
  rw [Q.trace,first_op a b,tr_smul]

/-- Take the trace of the second moment identity. -/
lemma trace_second (b : Fits Q (eig a)) :
    Q.avg (fun u => tr ((J a u)^2)) = 74/69 * tr (X^2) := by
  rw [Q.trace,second_op a b,tr_smul]

/-- Pair the operator second moment with a fixed matrix. -/
lemma trace_pair (b : Fits Q (eig a)) (P : Op ι) :
    Q.avg (fun u => tr (P*(J a u)^2)) = 74/69 * tr (P*X^2) := by
  rw [Q.trace]
  simp_rw [← Matrix.mul_smul,← Matrix.mul_sum,second_op a b,Matrix.mul_smul,tr_smul]

end

/-! costramp.tex and costcharge.tex eq:capoperators. The square of the
average costs at most the pinching of the original square. -/
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee

variable {X : Op ι} (h : 0 ≤ X)

section

/-- The square of a mean is bounded by the mean square for Hermitian inputs. -/
lemma mean_contraction (p : Draw A) (Y : A → Op ι) (g : ∀ a, 0 ≤ Y a) :
    (mix p.w Y)^2 ≤ mix p.w (fun a => Y a ^ 2) := by
  simpa only [pow_two,Matrix.mul_one] using
    mean_sandwich (1 : Op ι) p Y (fun a => (g a).posSemidef.isHermitian.eq) zero_le_one

/-- Bound the square of the total cutoff by the average of individual squares. -/
lemma total_contraction (u : ℝ) :
    (total S h u)^2 ≤ mix (Pts).w (fun x => mix (S.lines x).w
      (fun l => (test h (S.P x l) u)^2)) := by
  exact (mean_contraction (Pts) (fun x => atPoint S h x u) fun x =>
    mix_nn (S.lines x).pos _ fun l => cut_nn _ u).trans
    (m_mono _ fun x => mean_contraction (S.lines x) (fun l => test h (S.P x l) u)
      (fun l => cut_nn _ u))

/-- Compare the squares under a positive trace weight. -/
lemma price_contraction {P : Op ι} (p : 0 ≤ P) (u : ℝ) :
    tr (P*(total S h u)^2) ≤ (Pts).E (fun x => (S.lines x).E
      (fun l => tr (P*(test h (S.P x l) u)^2))) := by
  simpa only [← m_left,mixed_trace] using bound_right (total_contraction S h u) p

variable {Q : Grid} (b : Fits Q (spectra S h))
include b

/-- Bound the integrated price using the pinching of the original square. -/
lemma integrated_price {P : Op ι} (p : 0 ≤ P) :
    Q.avg (fun u => tr (P*(total S h u)^2)) ≤ 74/69 * tr (P*D S (X^2)) := by
  refine (Q.mono (price_contraction S h p)).trans ?_
  simp only [Grid.draw,D,← m_left,mixed_trace,← Draw.scale]
  apply Draw.mono
  intro x
  apply Draw.mono
  intro l
  rw [test,trace_pair _ (test_fits S h b x l)]
  exact mul_le_mul_of_nonneg_left (bound_right
    (sub_nonneg.mp (defect_pos (S.P x l) X h.posSemidef.isHermitian.eq)) p) (by norm_num)

/-- Transfer the integrated price to the propagated charge by trace symmetry. -/
lemma charge {K : Op ι} (p : 0 ≤ K) :
    β^2/(2*θ)*Q.avg (fun u => tr (priceOp S K*(total S h u)^2)) ≤
       (coeff/θ)*tr (K*tau S (X^2)) := by
  have e := mul_le_mul_of_nonneg_left (integrated_price S h b (price_pos S p))
    (show 0 ≤ β^2/(2*θ) by norm_num [β,θ])
  refine e.trans_eq ?_
  rw [priceOp,Matrix.smul_mul,tr_smul,geo_trace,tau]
  unfold coeff t β θ
  ring

end

/-! Recover mass and the exact variance loss
from the two moments in the polynomial comparison (sec:scaleprice). -/
section

/-- Average square trace before averaging cutoffs. -/
def pre (u : ℝ) := (Pts).E (fun x => (S.lines x).E
  (fun l => tr ((test h (S.P x l) u)^2)))

/-- Variance lost by squaring after averaging the cutoffs. -/
def spread (u : ℝ) := pre S h u - tr ((total S h u)^2)

include h in
omit [Field F] in
/-- Compute the squared mass of a pinching by a single trace pairing. -/
lemma mass_pinched (P : Projectors F ι) : tr ((pinch P X)^2) = tr (X*pinch P X) := by
  have l := diag_dot P X
  simp only [sqF,dot,pinch_star,h.posSemidef.isHermitian.eq] at l
  rw [pow_two,← l]

variable {Q : Grid} (b : Fits Q (spectra S h))
include b

/-- Recover the first moment of the full mean cutoff. -/
lemma first_total :
    Q.avg (fun u => tr (total S h u)) = 37/32 * tr (X * D S X) := by
  simp only [total,atPoint,bary,mixed_trace,Grid.draw,D,← m_left,
    ← Draw.scale]
  exact Draw.cong _ fun x => Draw.cong _ fun l => by
    rw [test,trace_first _ (test_fits S h b x l),mass_pinched h]

/-- Recover the second moment before taking the mean cutoff. -/
lemma second_pre : Q.avg (pre S h) = 74/69 * tr (X * D S X) := by
  unfold pre
  simp only [Grid.draw,D,← m_left,mixed_trace,← Draw.scale]
  exact Draw.cong _ fun x => Draw.cong _ fun l => by
    rw [test,trace_second _ (test_fits S h b x l),mass_pinched h]

/-- Express the integrated score by the pinched mass and the variance loss. -/
lemma score_total :
    Q.avg (fun u => score (total S h u)) =
      gain*(tr (X^2)-energy S X) - cv*β^2*Q.avg (spread S h) := by
  unfold spread score
  rw [Grid.add,Grid.mul,Grid.mul,Grid.sub,first_total S h b,second_pre S h b,energy,
    pow_two X]
  unfold gain cv powerRatio t β
  ring

end

/-! Reduce the linear price inequality to the
static comparison and the joint block and incidence estimate (sec:scaleprice). -/
open Real
local notation "C₁" => (Channel.variance (primary S))

/-- Compute energy by averaging off-diagonal squared norms. -/
lemma energy_off (a : Xᴴ = X) : energy S X =
    (Pts).E (fun x => (S.lines x).E (fun l => sqF (off (S.P x l) X))) := by
  simp only [energy,D,← m_left,mixed_trace,off_sq,← diag_dot,Draw.sub,Draw.const]
  simp only [sqF,dot,a]

/-- The energy of a positive input is nonnegative. -/
lemma en_pos (a : 0 ≤ X) : 0 ≤ energy S X := by
  rw [energy_off S a.posSemidef.isHermitian.eq]
  exact Draw.nn _ fun _ => Draw.nn _ fun _ => sqF_nn _

/-- The variance trace against an input square is nonnegative. -/
lemma var_pos (a : 0 ≤ X) : 0 ≤ tr (C₁ * X^2) :=
  positive_pair (Player.primary_pos _) (Channel.sq_pos a.posSemidef.isHermitian.eq)

/-- Joint cost at the actual eigenvalues. -/
def Joint : Prop :=
  ∀ {X : Op ι} (h : 0 ≤ X) (Q : Grid), Fits Q (spectra S h) →
    ce*β^2*Q.avg (fun u => energy S (total S h u)) + cv*β^2*Q.avg (spread S h) ≤
      expense (√(2*tr (C₁ * X^2))) (√(energy S X))

/-- Combine the static and joint bounds into a linear trace estimate. -/
theorem paid {K : Op ι} (p : 0 ≤ K) (s : Static S K) (j : Joint S) (a : 0 ≤ X) :
    Paid (tr (X^2)) (tr (C₁ * X^2)) (energy S X) (tr (K*tau S (X^2))) := by
  apply Bill.pay (var_pos S a) (en_pos S a)
  obtain ⟨Q,b,d⟩ := from_static S a s
  unfold digest at d
  rw [score_total S a b,Grid.add,Grid.mul,Grid.mul] at d
  linarith only [d,j a Q b,charge S a b p]

/-- Specialize the integrated comparison to the charge of a player. -/
theorem from_joint {f : A → Point F → F} (m : Player S f)
    (s : Static S (chargeOp m)) (j : Joint S) : TraceBound m := by
  intro Y l
  simpa only [pow_two] using paid S (charge_pos m) s j l

end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
