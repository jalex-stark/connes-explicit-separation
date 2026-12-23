import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Dinur/paper/costscaleprice.tex. Constants for the integrated
inequality with the actual 14.8 cutoff. All are rational. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
open Fee Real
namespace Bill

/-- The charge multiplier is positive (sec:scaleprice). -/
lemma coeff_pos : 0 < coeff := by norm_num [coeff,β,t]

/-- The normalized charge multiplier is nonnegative (sec:scaleprice). -/
lemma bp : 0 ≤ coeff/θ := (div_pos coeff_pos θ_pos).le

end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! Dinur/paper/costscaleprice.tex. The exact terminal theorem from
one local trace statement and one independent cubic record game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel
variable [CharP F 2] (s : Fin 18 ↪ F)

/-- The single-player estimate before instantiating any batch (sec:scaleprice). -/
def LocalTrace : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)), TraceBound m
variable [Nonempty X] (g : Source X Y I J F)

end MIPStar.GapFormal.ScalePrice.Codes
end

/-! Three scalar bounds underlying costramp.tex eq:rampdist. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000
variable {x y u : ℝ}
open Bill

/-- The mixed moment of nonnegative coordinates is nonnegative (eq:rampdist). -/
lemma mixed_nn (x y : ℝ) : 0 ≤ mixed x y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hu =>
    mul_nonneg (weight_nn hu) (mul_nonneg (wave_nn ..) (wave_nn ..))

/-- Bound the ramp distance by the sum of the two unmixed costs (eq:rampdist). -/
lemma simple (p : 0 ≤ x) (q : 0 ≤ y) : metric x y ≤ (x^10+y^10)/t := by
  rw [metric,div_le_iff₀ spos,same p,same q]
  unfold scale t
  linarith only [mixed_nn x y]

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Integrability of hard spectral
cutoffs, including zero eigenvalues and finite mixtures. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open Finset (univ)

/-- The weighted hard cutoff can be paired with any continuous matrix test
in eq:scalederivative. This avoids requiring continuity at spectral thresholds. -/
def Regular (Z : ℝ → Op ι) : Prop :=
  ∀ C : ℝ → Op ι, Continuous C →
    IntervalIntegrable (fun u => volumeWeight u * tr (Z u * C u)) MeasureTheory.volume 0 1

/-- In eq:scalederivative the singular weight is bounded on the support of each flag. -/
lemma flag_int {y : ℝ} (hy : 0 ≤ y) {g : ℝ → ℝ} (c : Continuous g) :
    IntervalIntegrable (fun u => volumeWeight u * (flag y u * g u)) MeasureTheory.volume 0 1 := by
  let r := fun u => volumeWeight (max (knot y) u) * g u
  have cr : Continuous r := by
    apply Continuous.mul _ c
    unfold volumeWeight
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun u => pow_ne_zero _ ((knot_pos hy).trans_le (le_max_left _ u)).ne'
  have e : (fun u => volumeWeight u * (flag y u * g u)) = (Ici (knot y)).indicator r := by
    funext u
    by_cases h : knot y ≤ u
    · simp only [Set.indicator_of_mem (mem_Ici.mpr h),r,max_eq_right h,flag,if_pos h,one_mul]
    · simp only [Set.indicator_of_notMem (mt mem_Ici.mp h),flag,if_neg h,zero_mul,mul_zero]
  rw [e,intervalIntegrable_iff]
  exact ((intervalIntegrable_iff.mp (cr.intervalIntegrable 0 1))).indicator measurableSet_Ici

/-- The averaged finite sum in eq:scalederivative is integrated term by term. -/
lemma finite_int {A : Type} [Fintype A] (v : A → ℝ → ℝ)
    (h : ∀ i, IntervalIntegrable (v i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun u => ∑ i, v i u) MeasureTheory.volume 0 1 := by
  rw [show (fun u => ∑ i, v i u) = ∑ i, v i from funext fun u => (Finset.sum_apply ..).symm]
  exact IntervalIntegrable.sum univ (fun i _ => h i)

/-- Regularity for the actual hard cutoff of a positive matrix (eq:scalederivative). -/
theorem regular_hard {X : Op ι} (a : 0 ≤ X) : Regular (hard a) := by
  let P := fun i : ι => act a fun j => if i = j then 1 else 0
  have e (u : ℝ) : hard a u = ∑ i, flag (root (eig a i)) u • P i := by
    simp only [P,hard,← map_smul,← map_sum]
    apply congrArg (act a)
    funext i
    simp [Finset.sum_apply]
  intro C c
  simp only [e,Finset.sum_mul,smul_mul_assoc,tr_sum,tr_smul,Finset.mul_sum]
  apply finite_int (fun i u => volumeWeight u * (flag (root (eig a i)) u * tr (P i * C u)))
  exact fun i => flag_int (root_pos (eig_nonneg a i)) (continuous_tr (continuous_const.mul c))

/-- Regularity is preserved by the finite averages of eq:scalederivative. -/
theorem regular_bary {A : Type} [Fintype A] (d : Draw A) {f : A → ℝ → Op ι}
    (z : ∀ i, Regular (f i)) : Regular (bary d f) := by
  intro C c
  simp only [bary,mix,Finset.sum_mul,smul_mul_assoc,tr_sum,tr_smul,Finset.mul_sum]
  apply finite_int (fun i u => volumeWeight u * (d.w i * tr (f i u * C u)))
  intro i
  simp_rw [mul_left_comm (volumeWeight _) (d.w i)]
  exact (z i C c).const_mul _

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Both integrands and
their exact relationship to the derivative of the boundary term. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open intervalIntegral
variable (m : Path G Z) {p q : ℝ → ℝ}

/-- The scalar expression obtained from the primitive in eq:scalederivative. -/
def eulerTerm (p q : ℝ → ℝ) := q * id - powerRatio • p

/-- A polynomial derivative evaluated at the averaged soft cutoff is continuous
in eq:scalederivative. -/
lemma poly_test (r : Primitive p q) : Continuous (fun u => fc (m.pos u) q) := by
  induction r with
  | nil => simp only [fc_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons]
    exact (continuous_const.smul (m.cont.pow n)).add ih

/-- Weighted continuity at the endpoints for the primitive in eq:scalederivative. -/
lemma weighted_poly (r : Primitive p q) :
    Continuous (fun u => volumeWeight u * tr (fc (m.pos u) p)) := by
  induction r with
  | nil =>
    simp only [fc_zero,show tr (0:Op ι) = 0 by simp [tr],mul_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons,tr_add,tr_smul,mul_add]
    apply Continuous.add _ ih
    have l := continuous_tr (m.weighted.mul (m.cont.pow n))
    simp_rw [mul_left_comm (volumeWeight _) a,← tr_smul (volumeWeight _),
      pow_succ',← smul_mul_assoc]
    exact continuous_const.mul l

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Pass scalar trace integrals
to a limit controlled by the first moment of the corresponding cutoff. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000

/-- Tolerances for polynomial approximation in eq:scalederivative. -/
def tolerance (n : ℕ) : ℝ := 1/((n : ℝ)+1)

/-- For eq:scalederivative, a common integrable bound on the rescaled errors
gives both integrability of the limit and convergence of the integrals. -/
theorem weighted_limit {F : ℕ → ℝ → ℝ} {f w : ℝ → ℝ}
    (i : ∀ n, IntervalIntegrable (F n) MeasureTheory.volume 0 1)
    (v : IntervalIntegrable w MeasureTheory.volume 0 1)
    (e : ∀ n, ∀ u ∈ Icc (0:ℝ) 1, |F n u - f u| ≤ tolerance n * w u) :
    IntervalIntegrable f MeasureTheory.volume 0 1 ∧
    Tendsto (fun n => ∫ u in (0:ℝ)..1, F n u) atTop (𝓝 (∫ u in (0:ℝ)..1, f u)) := by
  let μ := MeasureTheory.volume.restrict (Ioc (0:ℝ) 1)
  have inside : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ := MeasureTheory.volume) measurableSet_Ioc] with u hu
    exact Ioc_subset_Icc_self hu
  have a (n) : AEStronglyMeasurable (F n) μ := (i n).1.aestronglyMeasurable
  have l : ∀ᵐ u ∂μ, Tendsto (fun n => F n u) atTop (𝓝 (f u)) := by
    filter_upwards [inside] with u hu
    apply tendsto_iff_dist_tendsto_zero.mpr
    have t : Tendsto (fun n => tolerance n * w u) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (w u)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact e n u hu)
  let g := fun u => |F 0 u| + 2*w u
  have g₀ : Integrable g μ := ((i 0).abs.add (v.const_mul 2)).1
  have b (u) (hu : u ∈ Icc (0:ℝ) 1) : |f u| ≤ |F 0 u| + w u := by
    have t := e 0 u hu
    norm_num [tolerance] at t
    rw [abs_sub_comm] at t
    linarith only [t,abs_sub_abs_le_abs_sub (f u) (F 0 u)]
  have wn (u) (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ w u := by
    have t := e 0 u hu
    norm_num [tolerance] at t
    exact (abs_nonneg _).trans t
  have bf : ∀ᵐ u ∂μ, ‖f u‖ ≤ g u := by
    filter_upwards [inside] with u hu
    rw [Real.norm_eq_abs]
    unfold g
    linarith only [b u hu,wn u hu]
  have bn (n) : ∀ᵐ u ∂μ, ‖F n u‖ ≤ g u := by
    filter_upwards [inside] with u hu
    have t : tolerance n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    have d := (e n u hu).trans (mul_le_mul_of_nonneg_right t (wn u hu))
    rw [Real.norm_eq_abs]
    unfold g
    linarith only [d,b u hu,abs_sub_abs_le_abs_sub (F n u) (f u)]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ⟨g₀.mono' (aestronglyMeasurable_of_tendsto_ae _ a l) bf,?_⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact tendsto_integral_of_dominated_convergence g a g₀ bn l

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Uniformly approximate
the derivative and integrate to recover the anchored primitive. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000
open Finset (range sum_range_succ range_zero sum_empty)
open intervalIntegral Penalty Bill

/-- Real derivatives and the initial value of polynomial primitives in eq:scalederivative. -/
lemma primitive_calculus {p q : ℝ → ℝ} (r : Primitive p q) :
    p 0 = 0 ∧ Continuous q ∧ ∀ x, HasDerivAt p (q x) x := by
  induction r with
  | nil => exact ⟨rfl,continuous_const,fun x => hasDerivAt_const x 0⟩
  | cons n a _ ih =>
    refine ⟨by simp [ih.1],?_,?_⟩
    · exact (continuous_const.mul (continuous_id'.pow n)).add ih.2.1
    intro x
    apply ((((hasDerivAt_id' x).fun_pow (n+1)).const_mul a).add (ih.2.2 x)).congr_deriv
    simp only [Nat.add_sub_cancel,mul_one,mul_assoc]

/-- Termwise integration for the polynomial case of eq:scalederivative. -/
lemma primitive_integral {p q : ℝ → ℝ} (r : Primitive p q) (x : ℝ) :
    p x = ∫ y in (0:ℝ)..x, q y := by
  obtain ⟨l,c,d⟩ := primitive_calculus r
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => d y) (c.intervalIntegrable 0 x),l,sub_zero]

/-- Integrate coefficients starting at zero, exactly the polynomial format
used in the matrix differential calculation for eq:scalederivative. -/
lemma sum_primitive (c : ℕ → ℝ) (n : ℕ) :
    ∃ p, Primitive p (fun x => ∑ i ∈ range n, c i * x^i) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact ⟨_,Primitive.nil⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih
    have k := Primitive.cons n (c n / ((n+1:ℕ):ℝ)) h
    rw [div_mul_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)] at k
    simp_rw [sum_range_succ,add_comm _ (c n * _)]
    exact ⟨_,k⟩

/-- Approximate the derivative uniformly, as in the proof of eq:scalederivative. -/
theorem approximate_derivative {q : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1)) (n : ℕ) :
    ∃ p r, Primitive p r ∧ ∀ x ∈ Icc (0:ℝ) 1, |r x - q x| ≤ tolerance n := by
  obtain ⟨s,hs⟩ := exists_polynomial_near_of_continuousOn 0 1 q c (tolerance n)
    (by unfold tolerance; positivity)
  obtain ⟨p,k⟩ := sum_primitive s.coeff (s.natDegree+1)
  refine ⟨p,_,k,fun x hx => ?_⟩
  simpa only [Polynomial.eval_eq_sum_range] using (hs x hx).le

/-- In eq:scalederivative the primitive error must vanish at least linearly
at zero for the weighted soft cutoff to pay it. -/
lemma primitive_error {p r b q : ℝ → ℝ} {ε : ℝ} (d : Primitive p r)
    (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |r x - q x| ≤ ε)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |p x - b x| ≤ ε * x := by
  have k : Icc 0 x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  rw [primitive_integral d,e x hx,← integral_sub
    ((primitive_calculus d).2.1.intervalIntegrable 0 x)
    (ContinuousOn.intervalIntegrable_of_Icc hx.1 (c.mono k))]
  have l : ∀ y ∈ uIoc 0 x, ‖r y - q y‖ ≤ ε := by
    rw [uIoc_of_le hx.1]
    intro y hy
    rw [Real.norm_eq_abs]
    exact h y (k (Ioc_subset_Icc_self hy))
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hx.1] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y => r y - q y) l

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Trace errors without
commutation of the hard and soft averages. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

/-- Pass two-sided scalar error through the soft functional calculus and test
against any positive matrix, as required on the hard side of eq:scalederivative. -/
theorem trace_error {X Y : Op ι} (a : 0 ≤ X) (b : X ≤ 1) (d : 0 ≤ Y)
    {f g v : ℝ → ℝ} {ε : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε * v x) :
    |tr (Y * fc a f) - tr (Y * fc a g)| ≤ ε * tr (Y * fc a v) := by
  have k (s t : ℝ → ℝ) (l : ∀ x ∈ Icc (0:ℝ) 1, s x - t x ≤ ε * v x) :
      tr (Y * fc a s) - tr (Y * fc a t) ≤ ε * tr (Y * fc a v) := by
    have o : fc a (s-t) ≤ fc a (ε • v) :=
      fc_le a fun i => l _ ⟨eig_nonneg a i,spectrum_upper a b i⟩
    have w := HS.bound_right o d
    rwa [map_sub,Matrix.mul_sub,tr_sub,map_smul,Matrix.mul_smul,tr_smul] at w
  exact abs_sub_le_iff.mpr ⟨k f g fun x hx => (abs_sub_le_iff.mp (h x hx)).1,
    k g f fun x hx => (abs_sub_le_iff.mp (h x hx)).2⟩

/-- The scalar error in eq:scalederivative is proportional to the eigenvalue. -/
lemma euler_error {p r b q f : ℝ → ℝ} {ε : ℝ} (d : Primitive p r)
    (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x)
    (a : ∀ x ∈ Icc (0:ℝ) 1, |r x - q x| ≤ ε)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |eulerTerm p r x - f x| ≤ (ε*(1+powerRatio))*x := by
  have t : 0 ≤ powerRatio := by norm_num [powerRatio,Bill.t]
  have l : eulerTerm p r x - f x = x*(r x-q x) - powerRatio*(p x-b x) := by
    rw [h x hx]
    change r x * x - powerRatio * p x - _ = _
    ring
  rw [l]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg t]
  refine (add_le_add (mul_le_mul_of_nonneg_left (a x hx) hx.1)
    (mul_le_mul_of_nonneg_left (primitive_error d c e a x hx) t)).trans_eq ?_
  ring

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Explicit primitive and
its behavior at the possibly singular left endpoint. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000
open Bill intervalIntegral

/-- The integrand of the explicit primitive in eq:scalederivative. -/
def potentialWeight (f : ℝ → ℝ) (x : ℝ) := f x * x^(-1-powerRatio)

/-- The primitive b in eq:scalederivative, evaluated using real powers. -/
def potential (f : ℝ → ℝ) (x : ℝ) :=
  x^powerRatio * ∫ y in (0:ℝ)..x, potentialWeight f y

/-- The derivative specified by the scalar equation of eq:scalederivative.
It has the value zero at the origin for the supported penalties. -/
def potentialSlope (f : ℝ → ℝ) (x : ℝ) := (f x + powerRatio*potential f x)/x
variable {f : ℝ → ℝ} {η x : ℝ}

/-- Near zero the product defining the primitive integrand vanishes.
Truncating the base of the negative power gives continuity in eq:scalederivative. -/
lemma weight_cont (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1) := by
  have a : Continuous (fun x : ℝ => max η x) := by fun_prop
  have b : Continuous (fun x : ℝ => (max η x)^(-1-powerRatio)) :=
    a.rpow_const fun x => Or.inl ((pos.trans_le (le_max_left _ x)).ne')
  refine (c.mul b.continuousOn).congr ?_
  intro u hu
  simp only [Pi.mul_apply]
  by_cases h : η ≤ u
  · simp only [potentialWeight,max_eq_right h]
  · simp only [potentialWeight,zero u ⟨hu.1,(le_of_not_ge h)⟩,zero_mul]

/-- The explicit primitive vanishes on the same initial interval as f in
eq:scalederivative. -/
lemma potential_zero (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (hx : x ∈ Icc (0:ℝ) η) :
    potential f x = 0 := by
  have h : EqOn (potentialWeight f) (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    intro y hy
    rw [potentialWeight,zero y ⟨hy.1,hy.2.trans hx.2⟩,zero_mul]
  simp [potential,integral_congr h]

/-- Both factors of the explicit primitive extend continuously through zero
in eq:scalederivative. -/
lemma potential_cont (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1)) :
    ContinuousOn (potential f) (Icc (0:ℝ) 1) := by
  have c : Continuous (fun x : ℝ => x^powerRatio) :=
    Real.continuous_rpow_const (by norm_num [powerRatio,t])
  apply c.continuousOn.mul
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  refine continuousOn_primitive_interval ?_
  rw [uIcc_of_le zero_le_one]
  exact w.integrableOn_Icc

/-- The slope also extends by zero in eq:scalederivative. -/
lemma slope_cont (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    ContinuousOn (potentialSlope f) (Icc (0:ℝ) 1) := by
  have w := potential_cont (weight_cont c pos zero)
  have d : Continuous (fun x : ℝ => max η x) := by fun_prop
  have e := (c.add ((continuousOn_const (c := powerRatio)).mul w)).div d.continuousOn
    (fun x _ => (pos.trans_le (le_max_left _ x)).ne')
  refine e.congr ?_
  intro u hu
  simp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply]
  by_cases h : η ≤ u
  · simp only [potentialSlope,max_eq_right h]
  · have m : u ∈ Icc (0:ℝ) η := ⟨hu.1,le_of_not_ge h⟩
    simp only [potentialSlope,zero u m,potential_zero zero m,mul_zero,add_zero,zero_div]

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Differentiate and then
integrate the paper's explicit scalar primitive, including both endpoints. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000
open Bill intervalIntegral
variable {f : ℝ → ℝ} {η x : ℝ}

/-- The derivative of the explicit primitive on the open interval in
eq:scalederivative. The negative power cancels before division by x. -/
lemma potential_diff (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1))
    (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (potential f) (potentialSlope f x) x := by
  have l := w.mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1)
  have d := integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hx.1.le
      (w.mono (Icc_subset_Icc_right hx.2.le)))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo l x hx)
    (l.continuousAt (isOpen_Ioo.mem_nhds hx))
  have k := Real.hasDerivAt_rpow_const (p := powerRatio) (Or.inl hx.1.ne')
  apply (k.mul d).congr_deriv
  have a : x^powerRatio * x^(-1-powerRatio) = x⁻¹ := by
    rw [← Real.rpow_add hx.1,show powerRatio + (-1-powerRatio) = -1 by ring,
      Real.rpow_neg_one]
  rw [Real.rpow_sub_one hx.1.ne',potentialWeight,mul_left_comm (x^powerRatio) (f x),
    a,potentialSlope,potential]
  have xp := hx.1
  field_simp
  ring

/-- The continuous derivative integrates to the chosen primitive at every
spectral value including the knots in eq:scalederivative. -/
theorem potential_integral (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    potential f x = ∫ y in (0:ℝ)..x, potentialSlope f y := by
  have w := weight_cont c pos zero
  have sub : Icc 0 x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have d (u : ℝ) (hu : u ∈ Ioo (0:ℝ) x) :=
    potential_diff w (show u ∈ Ioo (0:ℝ) 1 from ⟨hu.1,hu.2.trans_le hx.2⟩)
  rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 ((potential_cont w).mono sub) d
    (ContinuousOn.intervalIntegrable_of_Icc hx.1 ((slope_cont c pos zero).mono sub)),
    potential_zero zero ⟨le_rfl,pos.le⟩,sub_zero]

/-- The first-order equation in eq:scalederivative holds at zero as well. -/
lemma potential_equation (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (x : ℝ) :
    f x = x*potentialSlope f x - powerRatio*potential f x := by
  by_cases h : x = 0
  · subst x
    have e : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,pos.le⟩
    rw [zero 0 e,potential_zero zero e,zero_mul,mul_zero,sub_zero]
  · rw [potentialSlope,mul_div_cancel₀ _ h,add_sub_cancel_right]

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The formula for a
continuous penalty vanishing near zero and the decoder's retained penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open Channel.Fee

/-- All four branches of the retained penalty agree at their adjacent knots
in the application of eq:scalederivative. -/
lemma retained_cont : Continuous (retained ∘ affine) := by
  have h : Continuous retained := by
    unfold retained
    refine Continuous.if_le continuous_const ?_ continuous_id' continuous_const ?_
    · refine Continuous.if_le (by unfold low; fun_prop) ?_ continuous_id' continuous_const ?_
      · refine Continuous.if_le (by unfold Penalty.mid; fun_prop)
          (by unfold high Penalty.mid; fun_prop) continuous_id' continuous_const ?_
        intro x hx
        subst x
        unfold high
        ring
      · intro x hx
        subst x
        rw [if_pos (by norm_num [keep])]
        norm_num [low,Penalty.mid]
    · intro x hx
      subst x
      rw [if_pos (by norm_num [sideFee,z,lam])]
      norm_num [low,sideFee,z,lam]
  exact h.comp (by unfold affine; fun_prop)

/-- One quarter is below the first knot in eq:scalederivative at the final parameters. -/
lemma retained_zero (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/4)) : (retained ∘ affine) x = 0 := by
  rw [Function.comp_apply,retained]
  apply if_pos
  norm_num [affine,β,sideFee,z,lam]
  linarith only [hx.2]

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The scalar integrating factor
compares a polynomial lower test with the true potential at one. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Bill Penalty Channel.Fee
open scoped Topology
set_option maxHeartbeats 1400000
open intervalIntegral

/-- Division by the initial factor gives a continuous polynomial, including at
zero. This is the boundary condition for the scalar use of eq:scalederivative. -/
lemma factor_primitive {p q : ℝ → ℝ} (k : Primitive p q) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ x, p x = x*r x := by
  induction k with
  | nil => exact ⟨fun _ => 0,continuous_const,fun x => (mul_zero x).symm⟩
  | cons n c _ ih =>
    obtain ⟨r,a,b⟩ := ih
    refine ⟨fun x => c*x^n + r x,by fun_prop,fun x => ?_⟩
    simp only [b x,pow_succ]
    ring

/-- The integrating factor is singular by itself. The product in
eq:scalederivative is continuous since 1 − 2/t is positive. -/
lemma normalized_cont {p q : ℝ → ℝ} (k : Primitive p q) :
    ContinuousOn (fun x : ℝ => x^(-powerRatio)*p x) (Icc 0 1) := by
  obtain ⟨r,a,b⟩ := factor_primitive k
  have pos : 0 < -powerRatio + 1 := by norm_num [powerRatio,t]
  have c : Continuous (fun x : ℝ => x^(-powerRatio+1)) :=
    Real.continuous_rpow_const pos.le
  refine (c.mul a).continuousOn.congr ?_
  intro x hx
  simp only [Pi.mul_apply,b x,← mul_assoc,Real.rpow_add_one' hx.1 pos.ne']

/-- A scalar Euler inequality in eq:scalederivative yields the required
comparison at one. Only the derivative of the polynomial needs a lower test. -/
theorem primitive_order {p q f : ℝ → ℝ} (k : Primitive p q)
    (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1))
    (s : ∀ x ∈ Icc (0:ℝ) 1, x*q x - powerRatio*p x ≤ f x) :
    p 1 ≤ potential f 1 := by
  let W := fun x => ∫ y in (0:ℝ)..x, potentialWeight f y
  let V := fun x : ℝ => x^(-powerRatio)*p x
  have a : ContinuousOn W (Icc 0 1) := by
    rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    refine continuousOn_primitive_interval ?_
    rw [uIcc_of_le zero_le_one]
    exact w.integrableOn_Icc
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ∃ d : ℝ, HasDerivAt (W - V) d x ∧ 0 ≤ d := by
    have l := w.mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1)
    have d : HasDerivAt W (potentialWeight f x) x := integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hx.1.le
        (w.mono (Icc_subset_Icc_right hx.2.le)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo l x hx)
      (l.continuousAt (isOpen_Ioo.mem_nhds hx))
    have r := Real.hasDerivAt_rpow_const (p := -powerRatio) (Or.inl hx.1.ne')
    refine ⟨_,d.sub (r.mul ((primitive_calculus k).2.2 x)),?_⟩
    have e : x^(-powerRatio) = x^(-1-powerRatio)*x := by
      rw [← Real.rpow_add_one hx.1.ne',show -1-powerRatio+1 = -powerRatio by ring]
    have b := mul_nonneg (sub_nonneg.mpr (s x (Ioo_subset_Icc_self hx)))
      (Real.rpow_nonneg hx.1.le (-1-powerRatio))
    rw [potentialWeight,e,show -powerRatio-1 = -1-powerRatio by ring]
    linarith only [b]
  have m : MonotoneOn (W - V) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (a.sub (normalized_cont k))
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,_⟩ := hd x hx
      exact d.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,b⟩ := hd x hx
      change 0 ≤ deriv (W - V) x
      rwa [d.deriv]
  have r := m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [W,V,(primitive_calculus k).1,sub_nonneg,potential] using r

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end
