import Connes.GapFormal.RampDigest
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Integrability of hard spectral
cutoffs, including zero eigenvalues and finite mixtures. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp

section
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

section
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

end

/-! Both integrands and
their exact relationship to the derivative of the boundary term. -/
open intervalIntegral

variable (m : Path G Z) {p q : ℝ → ℝ}

/-- Integrand from the soft cutoff in eq:scalederivative. -/
def softSide (m : Path G Z) (f : ℝ → ℝ) (u : ℝ) :=
  volumeWeight u * tr (fc (m.pos u) f)

/-- Integrand from the hard cutoff in eq:scalederivative. -/
def hardSide (m : Path G Z) (q : ℝ → ℝ) (u : ℝ) :=
  volumeWeight u * tr (Z u * fc (m.pos u) q)

/-- The scalar expression obtained from the primitive in eq:scalederivative. -/
def eulerTerm (p q : ℝ → ℝ) := q * id - powerRatio • p

/-- The order of the two matrices can be interchanged inside the trace.
This gives the sign of the difference in eq:scalederivative. -/
lemma slope_sub :
    slope m.pos q p Z = fun u => hardSide m q u - softSide m (eulerTerm p q) u := by
  funext u
  rw [slope,softSide,hardSide,eulerTerm,map_sub,map_mul,map_smul,fc_id,
    Matrix.mul_sub,tr_sub,tr_sub,tr_smul,rotate (Z u)]
  ring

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

/-- Both polynomial terms of eq:scalederivative are integrable, even when the
hard projections jump. -/
theorem poly_terms (z : Regular Z) (r : Primitive p q) :
    IntervalIntegrable (softSide m (eulerTerm p q)) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m q) MeasureTheory.volume 0 1 := by
  refine ⟨Continuous.intervalIntegrable ?_ 0 1,z _ (poly_test m r)⟩
  have k := continuous_tr ((poly_test m r).mul m.weighted)
  simp only [Pi.mul_apply,Matrix.mul_smul,tr_smul] at k
  unfold softSide eulerTerm
  simp_rw [map_sub,map_mul,map_smul,fc_id,tr_sub,tr_smul,mul_sub,
    mul_left_comm (volumeWeight _) powerRatio]
  exact k.sub ((continuous_const (y := powerRatio)).mul (weighted_poly m r))

/-- Fundamental theorem of calculus for the polynomial case of eq:scalederivative,
with both vanishing boundary terms. -/
theorem poly_identity (z : Regular Z) (r : Primitive p q) :
    (∫ u in (0:ℝ)..1, softSide m (eulerTerm p q) u) =
    (∫ u in (0:ℝ)..1, hardSide m q u) := by
  obtain ⟨l,v⟩ := poly_terms m z r
  have s : IntervalIntegrable (slope m.pos q p Z) MeasureTheory.volume 0 1 := by
    rw [slope_sub m]
    exact v.sub l
  have a := integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (boundary_cont m.pos m.cont m.radial r).continuousOn
    (fun x hx => boundary_diff m.pos Z (m.deriv x hx) hx.1 hx.2 r) s
  rw [boundary_zero,slope_sub m,integral_sub v l] at a
  exact (sub_eq_zero.mp a).symm

end

/-! Pass scalar trace integrals
to a limit controlled by the first moment of the corresponding cutoff. -/
section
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

/-! Uniformly approximate
the derivative and integrate to recover the anchored primitive. -/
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

end

/-! Trace errors without
commutation of the hard and soft averages. -/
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

/-- First moments dominate the weighted error on the soft side of eq:scalederivative. -/
lemma soft_error (m : Path G Z) {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε*(1+powerRatio)*x)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |softSide m f u - softSide m g u| ≤
      ε * ((1+powerRatio) * (volumeWeight u * tr (G u))) := by
  have k := trace_error (v := id) (m.pos u) (m.le u hu.1) (zero_le_one : (0:Op ι) ≤ 1) h
  rw [fc_id,Matrix.one_mul,Matrix.one_mul,Matrix.one_mul] at k
  rw [softSide,softSide,← mul_sub,abs_mul,abs_of_nonneg (weight_nn hu)]
  exact (mul_le_mul_of_nonneg_left k (weight_nn hu)).trans_eq (by ring)

/-- The hard trace is the integrable control on the other side of eq:scalederivative. -/
lemma hard_error (m : Path G Z) {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ ε)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |hardSide m f u - hardSide m g u| ≤ ε * (volumeWeight u * tr (Z u)) := by
  have k := trace_error (v := 1) (ε := ε) (f := f) (g := g) (m.pos u) (m.le u hu.1)
    (m.hard u) (fun x hx => by simpa only [Pi.one_apply,mul_one] using h x hx)
  rw [map_one,Matrix.mul_one] at k
  rw [hardSide,hardSide,← mul_sub,abs_mul,abs_of_nonneg (weight_nn hu)]
  exact (mul_le_mul_of_nonneg_left k (weight_nn hu)).trans_eq (by ring)

/-! Integrated trace formula
at the exponent 74/5 for any continuous derivative of an anchored primitive. -/
open Filter

variable {A : Type} [Fintype A]

/-- Both first moments are integrable in eq:scalederivative, including the
weight on the soft side used for approximating the primitive. -/
lemma controls (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable
      (fun u => (1+powerRatio) * (volumeWeight u * tr (G u))) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (fun u => volumeWeight u * tr (Z u)) MeasureTheory.volume 0 1 := by
  have w := continuous_tr m.weighted
  simp only [tr_smul] at w
  have v := z (fun _ => 1) continuous_const
  simp only [Matrix.mul_one] at v
  exact ⟨(w.intervalIntegrable 0 1).const_mul _,v⟩

/-- Both integrals in eq:scalederivative exist and have the same value.
Uniform approximation applies to the derivative. Spectral order then controls
the trace errors by the two corresponding first moments. -/
theorem scale_terms (m : Path G Z) (z : Regular Z)
    {b q f : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x) :
    IntervalIntegrable (softSide m f) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m q) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, softSide m f u) = (∫ u in (0:ℝ)..1, hardSide m q u) := by
  choose p r k a using approximate_derivative c
  have t (i) := poly_terms m z (k i)
  obtain ⟨l,v⟩ := controls m z
  obtain ⟨li,lf⟩ := weighted_limit (fun i => (t i).1) l
    (fun i => soft_error m (euler_error (k i) c e h (a i)))
  obtain ⟨vi,vf⟩ := weighted_limit (fun i => (t i).2) v (fun i => hard_error m (a i))
  refine ⟨li,vi,tendsto_nhds_unique ?_ vf⟩
  exact lf.congr (fun i => poly_identity m z (k i))

/-- The scale identity of costscaleprice.tex, eq:scalederivative, with
s = ((1-u)/u)^5. The imposed relation on the primitive is the fundamental theorem
of calculus at zero. No relation between the two eigenbases is assumed. -/
theorem scale_identity {G Z : ℝ → Op ι} (m : Path G Z) (z : Regular Z)
    {b q f : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (fc (m.pos u) f)) =
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u * fc (m.pos u) q)) :=
  (scale_terms m z c e h).2.2

/-- The identity eq:scalederivative for any finite law of positive matrices, at the actual
soft and hard spectral cutoffs of those matrices. -/
theorem scale_average (d : Draw A) {X : A → Op ι} (a : ∀ i, 0 ≤ X i)
    {b q f : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x) :
    let m := bary_path d (fun i => path_J (a i))
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (fc (m.pos u) f)) =
    (∫ u in (0:ℝ)..1, volumeWeight u *
      tr (bary d (fun i => hard (a i)) u * fc (m.pos u) q)) :=
  scale_identity (bary_path d fun i => path_J (a i))
    (regular_bary d fun i => regular_hard (a i)) c e h

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
