import Connes.GapFormal.GeometryInput
import Connes.Dinur.BridgeFourier.Characters

/-! Dinur/paper/costdirections.tex sec:directions. Extend the argument
in BridgeFourier.Probe.contract to functions that depend on the probe.
This is needed because the slope is visible. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Mixing
open Signal Connes.Dinur BridgeFourier Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {X Y I J Ω : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype Ω] [Nonempty X] [Nonempty Y] [Nonempty Ω] [Zero I] [Zero J]
  {A : Frame X I} {B : Frame Y J} (p : Ω → Probe A B)
  (f : Ω → X → ℝ)

/-- Uniform expectation agrees with the Fourier mean (sec:directions). -/
lemma avg (g : X → ℝ) : (Draw.uniform X).E g = mean g := by
  simp only [Draw.E,Draw.uniform,mean,Finset.mul_sum]

/-- Uniform variance agrees with the Fourier variance (sec:directions). -/
lemma var (g : X → ℝ) : Moving.variance (Draw.uniform X) g = BridgeFourier.variance g := by
  rw [Moving.variance,avg,avg,BridgeFourier.variance]

omit [Fintype Ω] [Nonempty Ω] in
/-- Pulling back along a probe preserves the uniform mean (sec:directions). -/
lemma pullback_mean (o : Ω) (g : X → ℝ) :
    (Draw.uniform Y).E (fun x => g ((p o).apply x)) = (Draw.uniform X).E g := by
  rw [avg,avg,(p o).mean_pull]

/-- Incidence of the images of the frequency maps bounds the variance of the average, retaining
the actual directional variances (sec:directions). -/
theorem varies {s : ℝ} (h : Probe.Incidence p s) :
    BridgeFourier.variance (fun x => mean (fun o => f o ((p o).apply x))) ≤
    s * mean (fun o => BridgeFourier.variance (f o)) := by
  let g := fun o x => f o ((p o).apply x)
  have e (j : J) : B.centered (fun x => mean (fun o => g o x)) j ≤
      s * mean (fun o => B.centered (g o) j) := by
    by_cases hj : j = 0
    · simp [hj,Frame.centered]
    simp only [Frame.centered,if_neg hj,B.coeff_average]
    exact support_bound _ _ s (fun o u => (p o).coeff_zero_of_miss (f o) j u) (h j hj)
  rw [← B.variance_eq]
  refine le_trans (sum_le_sum fun j _ => e j) (le_of_eq ?_)
  rw [← mul_sum,← mean_sum]
  have hv (o) : BridgeFourier.variance (g o) = BridgeFourier.variance (f o) := (p o).variance_pull _
  simp_rw [B.variance_eq,hv]

/-- Bound the variance of the averaged pullback by the incidence rate times the joint variance
(sec:directions). -/
theorem contract {s : ℝ} (h : Probe.Incidence p s) (hs : 0 ≤ s) :
    Moving.variance (Draw.uniform Y)
      (fun x => (Draw.uniform Ω).E (fun o => f o ((p o).apply x))) ≤
    s * Moving.variance (Draw.uniform (Ω × X)) (fun z => f z.1 z.2) := by
  simp only [var,avg]
  refine (varies p f h).trans (mul_le_mul_of_nonneg_left ?_ hs)
  have hv := variance_pos (Draw.uniform Ω) (fun o => mean (f o))
  rw [var,BridgeFourier.variance] at hv
  rw [BridgeFourier.variance,mean_prod,mean_prod]
  have e : mean (fun o => BridgeFourier.variance (f o)) =
      mean (fun o => mean (fun x => f o x^2)) - mean (fun o => mean (f o)^2) := by
    simp only [BridgeFourier.variance,mean,Finset.sum_sub_distrib,mul_sub]
  rw [e]
  exact sub_le_sub_left (sub_nonneg.mp hv) _

#print axioms varies
#print axioms contract
end MIPStar.GapFormal.ScalePrice.Mixing
