import Connes.Phase3Obstruction.PrismDensity

/-!
For an antitone nonnegative price L, on [0,2c] bound
density(t) L(t) by c L(t) + (t−c) L(c). The correction integrates
to zero. Above 2c the pointwise upper bound c already suffices.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open AltPort Crown Weighted MeasureTheory
open Set (Icc Ioc Ioi)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 790000

variable {c : ℝ} {d : ℕ} {X : CMatrix d}

theorem compensate {L : ℝ → ℝ} (h : Antitone L) (hl : ∀ t, 0 ≤ L t)
    (i : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable L volume a b)
    (hc : 1/100 ≤ c) (hu : c ≤ 1/4) :
    (∫ t in (1/100:ℝ)..99/100, density c t * L t) ≤ c*(∫ t in (0:ℝ)..99/100, L t) := by
  have i' (a b) (ha : 0 ≤ a) (hab : a ≤ b) :=
    (i a b ha hab).continuousOn_mul (continuousDensity c).continuousOn
  have h₀ : 0 ≤ 2*c := by linarith only [hc]
  have h₁ : 2*c ≤ 99/100 := by linarith only [hu]
  have w : Continuous (fun t : ℝ => t-c) := continuous_id.sub continuous_const
  have lo : (∫ t in (0:ℝ)..2*c, density c t * L t) ≤
      ∫ t in (0:ℝ)..2*c, c*L t+(t-c)*L c := by
    apply intervalIntegral.integral_mono_on h₀ (i' _ _ le_rfl h₀)
      (((i _ _ le_rfl h₀).const_mul c).add ((w.intervalIntegrable _ _).mul_const (L c)))
    intro t _
    have e := mul_le_mul_of_nonneg_right
      (show density c t ≤ t from (min_le_left _ _).trans (min_le_left _ _)) (hl t)
    rcases le_total t c with k|k
    · linarith only [e,mul_le_mul_of_nonpos_left (h k) (sub_nonpos.mpr k)]
    · linarith only [e,mul_le_mul_of_nonneg_left (h k) (sub_nonneg.mpr k)]
  have zero : (∫ t in (0:ℝ)..2*c, (t-c)*L c) = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _)
        intervalIntegrable_const,intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  rw [intervalIntegral.integral_add ((i _ _ le_rfl h₀).const_mul c)
    ((w.intervalIntegrable _ _).mul_const (L c)),zero,add_zero,intervalIntegral.integral_const_mul] at lo
  have hi : (∫ t in (2*c)..99/100, density c t * L t) ≤ c*(∫ t in (2*c)..99/100, L t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on h₁ (i' _ _ h₀ h₁) ((i _ _ h₀ h₁).const_mul c)
    intro t ht
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (max_le le_rfl (by linarith only [ht.1]))) (hl t)
  have small : 0 ≤ ∫ t in (0:ℝ)..1/100, density c t * L t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact mul_nonneg (le_min (le_min ht.1 (by linarith only [ht.2]))
      (le_max_of_le_left (by linarith only [hc]))) (hl t)
  apply le_trans (le_add_of_nonneg_left small)
  rw [intervalIntegral.integral_add_adjacent_intervals (i' _ _ le_rfl (by norm_num))
    (i' _ _ (by norm_num) (by norm_num)),
    ←intervalIntegral.integral_add_adjacent_intervals (i' _ _ le_rfl h₀) (i' _ _ h₀ h₁),
    ←intervalIntegral.integral_add_adjacent_intervals (i _ _ le_rfl h₀) (i _ _ h₀ h₁),mul_add]
  exact add_le_add lo hi

theorem pay (p : CMatrix d →ₗ[ℝ] ℝ) (hp : ∀ Y, 0 ≤ Y → 0 ≤ p Y)
    (hx : 0 ≤ X) (hc : 1/100 ≤ c) (hu : c ≤ 1/4) :
    (∫ s in (1/100:ℝ)..99/100, density c s * p (matrixSpectralCut X s)) ≤ c*p X := by
  let L := fun s => p (matrixSpectralCut X s)
  have h : Antitone L := by
    intro s t hst
    have z : matrixSpectralCut X t ≤ matrixSpectralCut X s := by
      unfold matrixSpectralCut
      apply cfc_mono _ (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)
      intro x _
      unfold spectralStep
      split_ifs <;> first | norm_num1; done | linarith
    exact sub_nonneg.mp ((map_sub p _ _).symm ▸ hp _ (sub_nonneg.mpr z))
  have l : ∀ t, 0 ≤ L t :=
    fun t => hp _ (matrixSpectralCut_isStarProjection hx.isSelfAdjoint.isHermitian t).nonneg
  obtain ⟨i,e⟩ := Cape.layer p hx
  apply le_trans (compensate h l (fun a b ha hab => ?_) hc hu)
  · apply mul_le_mul_of_nonneg_left _ (by linarith only [hc])
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 99/100),←e]
    exact setIntegral_mono_set i (Filter.Eventually.of_forall l)
      (Filter.Eventually.of_forall (fun _ ht => ht.1))
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact i.mono_set fun _ ht => ha.trans_lt ht.1

#print axioms pay
end MIPStar.Connes.Phase3Obstruction.Prism
