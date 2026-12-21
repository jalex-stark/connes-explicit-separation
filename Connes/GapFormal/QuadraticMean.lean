import Connes.GapFormal.MeanRoots

/-! Dinur/paper/costdirect.tex. Root mean squares for repeated changes
of state and measurement within a sampled law. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Draw
open Real Finset
set_option maxHeartbeats 600000

variable {Z : Type} [Fintype Z] (p : Draw Z)
  {f g : Z → ℝ}

/-- Uncentered quadratic mean (sec:direct). -/
def rms (f : Z → ℝ) := √(p.E fun z => (f z)^2)

/-- The root mean square of a nonnegative square root is the root of its mean (sec:direct). -/
lemma rms_root (h : ∀ z, 0 ≤ f z) :
    p.rms (fun z => √(f z)) = √(p.E f) := by
  simp only [rms,sq_sqrt (h _)]

/-- Pull a nonnegative scalar out of the root mean square (sec:direct). -/
lemma rms_scale {c : ℝ} (h : 0 ≤ c) (f : Z → ℝ) :
    p.rms (fun z => c*f z) = c*p.rms f := by
  simp only [rms,mul_pow,p.scale,sqrt_mul (sq_nonneg _),sqrt_sq h]

/-- Pull a nonnegative right multiplier out of the root mean square (sec:direct). -/
lemma rms_scale' {c : ℝ} (h : 0 ≤ c) (f : Z → ℝ) :
    p.rms (fun z => f z*c) = p.rms f*c := by
  simp only [rms,mul_pow,p.scale',sqrt_mul' _ (sq_nonneg _),sqrt_sq h]

/-- Root mean square respects pointwise bounds on nonnegative observables (sec:direct). -/
lemma rms_le (h : ∀ z, |f z| ≤ g z) : p.rms f ≤ p.rms g := by
  exact sqrt_le_sqrt (p.mono fun z => sq_le_sq.mpr ((h z).trans (le_abs_self _)))

/-- Triangle inequality for the root mean square (sec:direct). -/
lemma rms_add (f g : Z → ℝ) :
    p.rms (fun z => f z+g z) ≤ p.rms f+p.rms g := by
  refine p.triangle (fun z => sq_nonneg _) (fun z => sq_nonneg _) ?_
  intro z
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs]
  exact sq_le_sq.mpr ((abs_add_le _ _).trans (le_abs_self _))

/-- Lift a pointwise square-root bound to the root mean square (sec:direct). -/
lemma lift_root (hf : ∀ z, 0 ≤ f z) (h : ∀ z, √(f z) ≤ g z) :
    √(p.E f) ≤ p.rms g := by
  rw [← p.rms_root hf]
  exact p.rms_le fun z => by rw [abs_of_nonneg (sqrt_nonneg _)]; exact h z

/-- Average a pointwise two-root estimate (sec:direct). -/
lemma lift_add {u v : Z → ℝ} (h : ∀ z, √(f z) ≤ √(u z)+√(v z))
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) :
    √(p.E f) ≤ √(p.E u)+√(p.E v) :=
  p.triangle hu hv fun z => (sqrt_le_iff.mp (h z)).2

end MIPStar.GapFormal.Signal.Draw
