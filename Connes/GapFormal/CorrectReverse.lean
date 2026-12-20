import Connes.GapFormal.CorrectMix

/-! costdirections.tex. Mean conditional variance bound by adjointness. -/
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

variable [CharP F 2]

/-- Bound the variance of the mixture using a family of distinct slopes (sec:directions). -/
theorem mix_bound (h : Function.Injective m) :
    Moving.variance (Pts) (mix f m) ≤ (17/Fintype.card I)*spread f m := by
  have k := Curve.weighted (chartId F) h (fun i => atBase f (m i))
  rw [spread_eq f m] at k
  have e : mix f m = fun x => (Dirs).E
      (fun i => atBase f (m i) (base (m i) (chartId F x))) :=
    funext fun x => (Dirs).cong fun i => as_base f (m i) x
  rw [e]
  exact k

/-- Use adjointness to bound mean directional variance by the original variance (sec:directions). -/
theorem reverse_bound (h : Function.Injective m) :
    spread f m ≤ (17/Fintype.card I)*Moving.variance (Pts) f := by
  have p : (0:ℝ) < 17/Fintype.card I := by positivity
  have k := young (Pts) f (mix f m) p
  rw [mixed_inner] at k
  have t := (inv_mul_le_iff₀ p).mpr (mix_bound f m h)
  linarith only [k,t,le_abs_self (spread f m)]

#print axioms reverse_bound
end MIPStar.GapFormal.ScalePrice.Correction
