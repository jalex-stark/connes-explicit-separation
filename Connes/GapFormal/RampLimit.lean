import Connes.GapFormal.RampBalances
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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

#print axioms weighted_limit
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
