import Connes.GapFormal.CorrectCondition

/-! costdirections.tex. Moments of a conditional average on a slope subset. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

variable [Fintype I] [Nonempty I] (f : Point F → ℝ) (m : I → F)
local notation "Dirs" => (Draw.uniform I)

/-- Average conditional line means over a family of slopes (sec:directions). -/
def mix (x : Point F) := (Dirs).E fun i => along f (m i) x
/-- Variance of the conditional mean at one slope (sec:directions). -/
def lineVar (s : F) := (Pts).E fun x => (along f s x-(Pts).E f)^2
/-- Mean of the conditional variances over the slope family (sec:directions). -/
def spread := (Dirs).E fun i => lineVar f (m i)

/-- The mixture of conditional means has the original mean (sec:directions). -/
lemma mix_E : (Pts).E (mix f m) = (Pts).E f := by
  unfold mix
  rw [Draw.flip]
  simp only [along_E,Draw.const]

/-- Compute the directional variance from the second moment (sec:directions). -/
lemma lineVar_eq (s : F) :
    lineVar f s = (Pts).E (fun x => (along f s x)^2)-((Pts).E f)^2 := by
  have i := dist_moment (Pts) (along f s)
  rw [along_E] at i
  exact i

/-- The centered pairing with the mixture equals mean directional variance (sec:directions). -/
lemma mixed_inner :
    (Pts).E (fun x => f x * mix f m x) - (Pts).E f*(Pts).E (mix f m) = spread f m := by
  rw [mix_E,← pow_two]
  simp only [mix,← Draw.scale]
  rw [Draw.flip]
  simp only [project,spread,lineVar_eq,Draw.sub,Draw.const]

/-- Compute mean directional variance on the slope and intercept space (sec:directions). -/
lemma spread_eq [CharP F 2] :
    Moving.variance (Draw.uniform (I × Tail F)) (fun z => atBase f (m z.1) z.2) =
      spread f m := by
  simp only [Moving.variance,uniform_prod]
  have k (i : I) : (Draw.uniform (Tail F)).E (atBase f (m i)) = (Pts).E f :=
    (eval_base f (m i) id).trans (along_E f _)
  simp only [eval_base f _ (fun t => t^2),k,Draw.const,spread,lineVar_eq,Draw.sub]

#print axioms mixed_inner
#print axioms spread_eq
end MIPStar.GapFormal.ScalePrice.Correction
