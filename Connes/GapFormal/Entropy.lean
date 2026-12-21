import Connes.Dinur.BridgeLift.Factor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! Dinur/paper/power.tex, eq:res. Adapt the finite quadrature of
BridgeLift/Quadrature.lean to include x log x on exactly the same nodes. -/
noncomputable section
namespace MIPStar.GapFormal

section
open Set MeasureTheory Connes.Dinur.BridgeLift

/-- Compactified entropy integrand, including value zero at a zero eigenvalue. -/
def fee (p x : ℝ) : ℝ := x * (x - 1) * rat p x

/-- Two base moments of the compactified resolvent, also used with image prices. -/
def resolventKernel (b : Bool) (x u : ℝ) : ℝ :=
  2 * u * (if b then fee (u^2) x else rat (u^2) x * rat (u^2) x)

/-- The interpolated denominator is positive at interior quadrature nodes. -/
private lemma denom_pos {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - u ^ 2) * x + u ^ 2 := by
  by_cases hz : u = 0
  · simpa [hz] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by nlinarith [hu.1, hu.2]) hx.le)
    (sq_pos_of_ne_zero hz)

/-- Both compactified kernels are continuous at every positive spectral value. -/
lemma resolventKernel_continuous (b : Bool) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (resolventKernel b x) (Icc (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun u => rat (u ^ 2) x) (Icc (0 : ℝ) 1) := by
    unfold rat
    exact ContinuousOn.inv₀ (by fun_prop) (fun _ hu => (denom_pos hx hu).ne')
  cases b
  · exact ContinuousOn.mul (by fun_prop) (hc.mul hc)
  · exact ContinuousOn.mul (by fun_prop) (continuousOn_const.mul hc)

/-- The squared resolvent integrates to the reciprocal eigenvalue. -/
lemma square_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in (0 : ℝ)..1, resolventKernel false x u) = x⁻¹ := by
  let F : ℝ → ℝ := fun u => u ^ 2 / (((1 - u ^ 2) * x + u ^ 2) * x)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (resolventKernel false x u) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have hn := (denom_pos hx hu).ne'
    have hs := (hasDerivAt_id' u).pow 2
    have ht := ((((hs.const_sub 1).mul_const x).add hs).mul_const x)
    convert hs.div ht (mul_ne_zero hn hx.ne') using 1
    simp only [resolventKernel, Bool.false_eq_true, if_false, rat, Pi.pow_apply, Pi.add_apply]
    field_simp
    ring
  have hi := (resolventKernel_continuous false hx).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F]

/-- The fee kernel integrates to the entropy contribution of one eigenvalue. -/
lemma fee_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in (0 : ℝ)..1, resolventKernel true x u) = x * Real.log x := by
  let F : ℝ → ℝ := fun u => -x * Real.log ((1 - u^2)*x + u^2)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (resolventKernel true x u) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have hn := (denom_pos hx hu).ne'
    have hs := (hasDerivAt_id' u).pow 2
    have ht := ((hs.const_sub 1).mul_const x).add hs
    convert (ht.log hn).const_mul (-x) using 1
    simp only [resolventKernel, if_true, fee, rat, Pi.pow_apply, Pi.add_apply, div_eq_mul_inv]
    ring
  have hi := (resolventKernel_continuous true hx).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F]

variable {κ : Type}

/-- One finite rule realizes the Gram factor and the entropy potential simultaneously. -/
structure EntropyRule (s : κ → ℝ) extends Rule s where
  entropy : ∀ i, 0 ≤ s i → (∑ j, w j * fee (p j) (s i)) = s i * Real.log (s i)

/-- Exact quadrature for the two moments in eq:res. Zero eigenvalues incur no fee. -/
theorem entropy_rule [Fintype κ] (s : κ → ℝ) : Nonempty (EntropyRule s) := by
  classical
  let d : κ → ℝ := fun i => if 0 < s i then s i else 1
  have hp (i : κ) : 0 < d i := by unfold d; split <;> positivity
  let f : ℝ → Bool × κ → ℝ := fun u i => resolventKernel i.1 (d i.2) u
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr (fun i => resolventKernel_continuous i.1 (hp i.2))
  obtain ⟨n, w, x, hw, hx, hi⟩ := finite_integral f hc
  let p : Fin n → ℝ := fun j => if x j = 0 then 1 else x j ^ 2
  refine ⟨⟨⟨n, p, fun j => w j * (2 * x j), ?_, ?_, ?_⟩, ?_⟩⟩
  · intro j
    unfold p
    split
    · exact ⟨zero_lt_one, le_rfl⟩
    · rename_i hj
      exact ⟨sq_pos_of_ne_zero hj, by nlinarith [(hx j).1, (hx j).2]⟩
  · intro j
    exact mul_nonneg (hw j) (mul_nonneg (by norm_num) (hx j).1)
  · intro i hsi
    have hd : d i = s i := if_pos hsi
    refine Eq.trans ?_ ((hi (false,i)).trans ((square_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]
  · intro i hsi
    rcases hsi.eq_or_lt with hz | hs
    · simp [← hz, fee]
    have hd : d i = s i := if_pos hs
    refine Eq.trans ?_ ((hi (true,i)).trans ((fee_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]

end

/-! Dinur/paper/power.tex, eq:res. Pointwise operator bound at one quadrature node. -/
section
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X A : Op ι}
variable (hx : 0 ≤ X) (ha : 0 ≤ A) {p : ℝ}

/-- The contraction is positive, so its square is dominated by the first power. -/
lemma res_square_le (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    gram (p • res hx p) ≤ p • res hx p := by
  rw [gram, res, ← map_smul, act_hermitian, ← map_mul]
  apply act_mono
  intro i
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, rat]
  have hn := mul_nonneg (sub_nonneg.mpr hp.2) (eig_nonneg hx i)
  have hd := add_pos_of_nonneg_of_pos hn hp.1
  apply mul_le_of_le_one_left (mul_nonneg hp.1.le (inv_nonneg.mpr hd.le))
  rw [← div_eq_mul_inv, div_le_one hd]
  exact le_add_of_nonneg_left hn

/-- The noncommutative cross terms cancel in the difference of the two resolvent numerators. -/
private lemma cross_den (X A : Op ι) (p : ℝ) :
    den A p * (X - 1) - (A - 1) * den X p = X - A := by
  simp only [den, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- First divided difference in compactified coordinates. Order of factors is essential. -/
lemma offset_difference (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (X - 1) * res hx p - (A - 1) * res ha p = res ha p * (X - A) * res hx p := by
  have hc : (A - 1) * res ha p = res ha p * (A - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, res_mul, block]
  rw [hc]
  conv_rhs => rw [← cross_den X A p, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc (res ha p) (den A p), res_den ha hp, Matrix.one_mul,
    ← Matrix.mul_assoc (res ha p) (A - 1), Matrix.mul_assoc _ (den X p),
    den_res hx hp, Matrix.mul_one]

/-- Rational entropy integrand in functional calculus. -/
def chargeAt (p : ℝ) := (X - 1) * block hx p

/-- The linear term cancels on taking the conditional mean. -/
def linearAt (p : ℝ) (U : Op ι) :=
  U * block ha p + p • ((A - 1) * res ha p * U * res ha p)

/-- Exact noncommutative remainder, before estimating the square. -/
lemma remainder (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    chargeAt hx p - chargeAt ha p - linearAt ha p (X - A) =
      ((X - A) * res ha p)ᴴ * (p • res hx p) * ((X - A) * res ha p) := by
  have h : chargeAt hx p - chargeAt ha p =
      (X - A) * block ha p + (X - 1) * (block hx p - block ha p) := by
    unfold chargeAt
    noncomm_ring
  rw [h, linearAt, add_sub_add_left_eq_sub, block_difference hx ha hp]
  simp only [conjTranspose_mul, conjTranspose_sub, res_star,
    hx.posSemidef.isHermitian.eq, ha.posSemidef.isHermitian.eq,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  congr 1
  simp only [← Matrix.mul_assoc, ← Matrix.sub_mul]
  rw [offset_difference hx ha hp]

/-- eq:res in one block with the first-order term left explicit. -/
theorem node_bound (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    gram (block hx p - block ha p) ≤ chargeAt hx p - chargeAt ha p -
      linearAt ha p (X - A) := by
  rw [remainder hx ha hp, block_difference hx ha hp, Matrix.mul_assoc]
  simpa only [gram, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    using star_left_conjugate_le_conjugate (res_square_le hx hp) ((X - A) * res ha p)

end

/-! Dinur/paper/power.tex, eq:res and the inequalities at the endpoints of the
two potential telescopes. All matrices, including the factors, are finite. -/
section
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Finset Unitary
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1000000

variable {ι T Ω : Type} [Fintype ι] [DecidableEq ι] {A : Op ι}

/-- The function x log x applied to an effect, extended by zero outside the positive cone. -/
def entropy (A : Op ι) : Op ι :=
  if h : 0 ≤ A then act h (fun i => eig h i * Real.log (eig h i)) else 0

/-- Each eigenvalue of an effect is at most one. -/
private lemma eig_le (ha : 0 ≤ A) (hu : A ≤ 1) (i : ι) : eig ha i ≤ 1 := by
  have hh : 0 ≤ act ha (1 - eig ha) := by rw [map_sub, map_one, act_eig]; exact sub_nonneg.mpr hu
  have hd := hh.posSemidef
  change (conjStarAlgAut ℂ _ ha.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ (1 - eig ha)))).PosSemidef at hd
  rw [conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at hd
  exact sub_nonneg.mp (Complex.zero_le_real.mp (hd i))

/-- Both flag potentials are nonpositive. -/
theorem entropy_nonpos (ha : 0 ≤ A) (hu : A ≤ 1) : entropy A ≤ 0 := by
  rw [entropy, dif_pos ha]
  refine le_trans ?_ (map_zero (act ha)).le
  apply act_mono
  intro i
  exact mul_nonpos_of_nonneg_of_nonpos (eig_nonneg ha i)
    (Real.log_nonpos (eig_nonneg ha i) (eig_le ha hu i))

/-- The affine tangent at a positive point minorizes scalar entropy. -/
lemma scalar_tangent {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    (Real.log p + 1) * x - p ≤ x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp [hp.le]
  have hl := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [Real.log_div hp.ne' h.ne'] at hl
  have he := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at he
  linarith only [he]

/-- A single common tangent at the *global* accepted mass suffices for log-sum. -/
theorem entropy_tangent (ha : 0 ≤ A) {p : ℝ} (hp : 0 < p) :
    (Real.log p + 1) • A - p • (1 : Op ι) ≤ entropy A := by
  rw [entropy, dif_pos ha]
  refine le_trans (le_of_eq (show _ = act ha ((Real.log p + 1) • eig ha - p • 1) from ?_)) ?_
  · rw [map_sub, map_smul, map_smul, map_one, act_eig]
  apply act_mono
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact scalar_tangent (eig_nonneg ha i) hp

/-- Compute the operator charge by applying the scalar fee to the spectrum. -/
lemma chargeAt_spectral (ha : 0 ≤ A) (p : ℝ) :
    chargeAt ha p = act ha (fun i => fee p (eig ha i)) := by
  have he : A - 1 = act ha (eig ha - 1) := by rw [map_sub, map_one, act_eig]
  rw [chargeAt, he, block_act, ← map_mul]
  apply congrArg (act ha)
  funext i
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, fee]
  ring

variable {D : T → Op ι} {pos : ∀ t, 0 ≤ D t} (Q : EntropyRule (spectra D pos))

/-- The finite sum for the potential is exact on every matrix in the family. -/
lemma charge_total (t : T) :
    (∑ j, Q.w j • chargeAt (pos t) (Q.p j)) = entropy (D t) := by
  rw [entropy, dif_pos (pos t)]
  simp_rw [chargeAt_spectral, ← map_smul]
  rw [← map_sum]
  apply congrArg (act (pos t))
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Q.entropy (t, i) (eig_nonneg (pos t) i)

variable [Fintype Ω]

/-- The linear correction vanishes in the weighted mean. -/
private lemma linear_cancel (ha : 0 ≤ A) (p : ℝ) (v : Ω → Op ι) (w : Ω → ℝ)
    (he : (∑ i, w i • v i) = 0) : (∑ i, w i • linearAt ha p (v i)) = 0 := by
  have h : (∑ i, w i • linearAt ha p (v i)) = linearAt ha p (∑ i, w i • v i) := by
    simp only [linearAt, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, Finset.smul_sum, sum_add_distrib, smul_comm p]
  rw [h, he]
  simp [linearAt]

/-- At one node, the average Gram difference is paid for by the increase in charge. -/
lemma node_average (t : T) (u : Ω → T) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hm : (∑ i, w i • D (u i)) = D t)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (∑ i, w i • gram (block (pos (u i)) p - block (pos t) p)) ≤
      (∑ i, w i • chargeAt (pos (u i)) p) - chargeAt (pos t) p := by
  have h : (∑ i, w i • (D (u i) - D t)) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hm, hs, one_smul, sub_self]
  refine (sum_le_sum (s := univ) fun i _ => smul_le_smul_of_nonneg_left
    (node_bound (pos (u i)) (pos t) hp) (hw i)).trans_eq ?_
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hs, one_smul]
  rw [linear_cancel (pos t) p (fun i => D (u i) - D t) w h, sub_zero]

/-- eq:res. Conditional entropy controls the square change of one finite common factor.
This is an operator inequality without a trace or a commutativity hypothesis. -/
theorem entropy_shift (t : T) (u : Ω → T) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hm : mix w (fun i => D (u i)) = D t) :
    mix w (fun i => gram (matrixAt Q.toRule (u i) - matrixAt Q.toRule t)) ≤
      mix w (fun i => entropy (D (u i))) - entropy (D t) := by
  simp only [mix, matrixAt, stack_sub, gram_stack _ Q.weight, Finset.smul_sum]
  rw [sum_comm]
  simp_rw [smul_comm (w _), ← Finset.smul_sum]
  refine (sum_le_sum (s := univ) fun j _ => smul_le_smul_of_nonneg_left
    (node_average (pos := pos) t u w hw hs hm (Q.node j)) (Q.weight j)).trans_eq ?_
  simp only [smul_sub, sum_sub_distrib, charge_total Q, Finset.smul_sum]
  rw [sum_comm]
  simp_rw [smul_comm (Q.w _), ← Finset.smul_sum, charge_total Q]

end

end MIPStar.GapFormal
