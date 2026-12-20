import Connes.GapFormal.CorrectShift

/-! costdirections.tex. The line mean is the conditional expectation given the intercept. -/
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


variable (f : Point F → ℝ) (s : F)

/-- Average along the line with a given slope and intercept (sec:directions). -/
def atBase (b : Tail F) := (Par).E fun t => f (run (Fin.cons s b) t)

/-- The directional mean depends only on the intercept (sec:directions). -/
lemma as_base (x : Point F) : along f s x = atBase f s (base s x) := by
  simp only [along,run_shift]
  exact uniform_equiv (Equiv.addLeft (x 0)) (fun t => f (run (name x s) t))

/-- A uniform point gives a uniform intercept at a fixed slope (sec:directions). -/
lemma base_E [CharP F 2] (g : Tail F → ℝ) :
    (Pts).E (fun x => g (base s x)) = (Draw.uniform (Tail F)).E g :=
  Mixing.pullback_mean (fun t : F => probe t) s g

/-- Transfer a function of the conditional mean to intercept coordinates (sec:directions). -/
lemma eval_base [CharP F 2] (g : ℝ → ℝ) :
    (Draw.uniform (Tail F)).E (fun b => g (atBase f s b)) =
    (Pts).E (fun x => g (along f s x)) := by
  simp only [as_base,base_E s (fun b => g (atBase f s b))]

/-- Pairing with a line mean gives the second moment of that mean (sec:directions). -/
lemma project : (Pts).E (fun x => f x*along f s x) =
    (Pts).E (fun x => (along f s x)^2) := by
  rw [← along_E (fun x => f x*along f s x) s]
  refine (Pts).cong fun x => ?_
  rw [along]
  simp only [along_const,Draw.scale']
  rw [pow_two]
  rfl

#print axioms base_E
#print axioms project
end MIPStar.GapFormal.ScalePrice.Correction
