import Connes.GapFormal.Remainder

/-! Dinur/paper/power.tex, eq:res and the inequalities at the endpoints of the
two potential telescopes. All matrices, including the factors, are finite. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Finset Unitary
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1000000

variable {ι T Ω : Type} [Fintype ι] [DecidableEq ι] {A : Op ι}

/-- The function x log x applied to an effect, extended by zero outside the positive cone
(eq:res). -/
def entropy (A : Op ι) : Op ι :=
  if h : 0 ≤ A then act h (fun i => eig h i * Real.log (eig h i)) else 0

/-- Each eigenvalue of an effect is at most one (eq:res). -/
private lemma eig_le (ha : 0 ≤ A) (hu : A ≤ 1) (i : ι) : eig ha i ≤ 1 := by
  have hh : 0 ≤ act ha (1 - eig ha) := by rw [map_sub, map_one, act_eig]; exact sub_nonneg.mpr hu
  have hd := hh.posSemidef
  change (conjStarAlgAut ℂ _ ha.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ (1 - eig ha)))).PosSemidef at hd
  rw [conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at hd
  exact sub_nonneg.mp (Complex.zero_le_real.mp (hd i))

/-- Both flag potentials are nonpositive (eq:res). -/
theorem entropy_nonpos (ha : 0 ≤ A) (hu : A ≤ 1) : entropy A ≤ 0 := by
  rw [entropy, dif_pos ha]
  refine le_trans ?_ (map_zero (act ha)).le
  apply act_mono
  intro i
  exact mul_nonpos_of_nonneg_of_nonpos (eig_nonneg ha i)
    (Real.log_nonpos (eig_nonneg ha i) (eig_le ha hu i))

/-- The affine tangent at a positive point minorizes scalar entropy (eq:res). -/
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

/-- A single common tangent at the *global* accepted mass suffices for log-sum (eq:res). -/
theorem entropy_tangent (ha : 0 ≤ A) {p : ℝ} (hp : 0 < p) :
    (Real.log p + 1) • A - p • (1 : Op ι) ≤ entropy A := by
  rw [entropy, dif_pos ha]
  refine le_trans (le_of_eq (show _ = act ha ((Real.log p + 1) • eig ha - p • 1) from ?_)) ?_
  · rw [map_sub, map_smul, map_smul, map_one, act_eig]
  apply act_mono
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact scalar_tangent (eig_nonneg ha i) hp

/-- Compute the operator charge by applying the scalar fee to the spectrum (eq:res). -/
lemma chargeAt_spectral (ha : 0 ≤ A) (p : ℝ) :
    chargeAt ha p = act ha (fun i => fee p (eig ha i)) := by
  have he : A - 1 = act ha (eig ha - 1) := by rw [map_sub, map_one, act_eig]
  rw [chargeAt, he, block_act, ← map_mul]
  apply congrArg (act ha)
  funext i
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, fee]
  ring

variable {D : T → Op ι} {pos : ∀ t, 0 ≤ D t} (Q : EntropyRule (spectra D pos))

/-- The finite sum for the potential is exact on every matrix in the family (eq:res). -/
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

/-- The linear correction vanishes in the weighted mean (eq:res). -/
private lemma linear_cancel (ha : 0 ≤ A) (p : ℝ) (v : Ω → Op ι) (w : Ω → ℝ)
    (he : (∑ i, w i • v i) = 0) : (∑ i, w i • linearAt ha p (v i)) = 0 := by
  have h : (∑ i, w i • linearAt ha p (v i)) = linearAt ha p (∑ i, w i • v i) := by
    simp only [linearAt, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, Finset.smul_sum, sum_add_distrib, smul_comm p]
  rw [h, he]
  simp [linearAt]

/-- At one node, the average Gram difference is paid for by the increase in charge (eq:res). -/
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

#print axioms entropy_nonpos
#print axioms entropy_tangent
#print axioms entropy_shift
end MIPStar.GapFormal
