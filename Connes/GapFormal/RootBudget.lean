import Connes.GapFormal.TraceOrder

/-! Dinur/paper/costdirect.tex and costcoherent.tex.
Common root-mean-square operations for finite sums and laws (sec:direct). -/
noncomputable section

namespace MIPStar.GapFormal.Signal
open Real Finset
set_option maxHeartbeats 1000000

variable {T : Type} [Fintype T] {f g h : T → ℝ}

/-- Sum pointwise product bounds using Cauchy's inequality. -/
lemma sum_cs (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hu : ∀ z, h z ≤ √(f z)*√(g z)) :
    ∑ z, h z ≤ √(∑ z, f z)*√(∑ z, g z) :=
  (sum_le_sum fun z _ => hu z).trans (sum_sqrt_mul_sqrt_le univ hf hg)

/-- Triangle inequality for square roots of finite sums. -/
theorem sum_triangle (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hu : ∀ z, h z ≤ (√(f z)+√(g z))^2) :
    √(∑ z, h z) ≤ √(∑ z, f z)+√(∑ z, g z) := by
  rw [sqrt_le_iff,add_sq,sq_sqrt (sum_nonneg fun z _ => hf z),
    sq_sqrt (sum_nonneg fun z _ => hg z)]
  refine ⟨by positivity,?_⟩
  have e := sum_le_sum (s:=univ) fun z _ => hu z
  simp only [add_sq,sq_sqrt (hf _),sq_sqrt (hg _),mul_assoc,Finset.sum_add_distrib,
    ← Finset.mul_sum] at e
  linarith only [e,sum_sqrt_mul_sqrt_le univ hf hg]

namespace Draw
variable (p : Draw T)

/-- Average a product bound using Cauchy's inequality. -/
theorem cs (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hu : ∀ z, h z ≤ √(f z)*√(g z)) :
    p.E h ≤ √(p.E f)*√(p.E g) := by
  apply sum_cs (fun z => mul_nonneg (p.pos z) (hf z)) (fun z => mul_nonneg (p.pos z) (hg z))
  intro z
  rw [sqrt_mul (p.pos z),sqrt_mul (p.pos z),mul_mul_mul_comm,mul_self_sqrt (p.pos z)]
  exact mul_le_mul_of_nonneg_left (hu z) (p.pos z)

/-- Triangle inequality for root mean squares under a draw. -/
theorem triangle (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hu : ∀ z, h z ≤ (√(f z)+√(g z))^2) :
    √(p.E h) ≤ √(p.E f)+√(p.E g) := by
  apply sum_triangle (fun z => mul_nonneg (p.pos z) (hf z))
    (fun z => mul_nonneg (p.pos z) (hg z))
  intro z
  rw [sqrt_mul (p.pos z),sqrt_mul (p.pos z),← mul_add,mul_pow,sq_sqrt (p.pos z)]
  exact mul_le_mul_of_nonneg_left (hu z) (p.pos z)

/-- Cauchy inequality over a finite family and an outer draw. -/
theorem stack_cs {A : Type} [Fintype A] {f g h : T → A → ℝ}
    (hf : ∀ z i, 0 ≤ f z i) (hg : ∀ z i, 0 ≤ g z i)
    (hu : ∀ z i, h z i ≤ √(f z i)*√(g z i)) :
    p.E (fun z => ∑ i, h z i) ≤
      √(p.E (fun z => ∑ i, f z i))*√(p.E (fun z => ∑ i, g z i)) :=
  p.cs (fun z => sum_nonneg fun i _ => hf z i) (fun z => sum_nonneg fun i _ => hg z i)
    (fun z => sum_cs (hf z) (hg z) (hu z))

end Draw

end MIPStar.GapFormal.Signal

/-! Dinur/paper/costdirect.tex. Root mean squares for repeated changes
of state and measurement within a sampled law (sec:direct). -/
namespace MIPStar.GapFormal.Signal.Draw

section
open Real Finset
set_option maxHeartbeats 600000

variable {Z : Type} [Fintype Z] (p : Draw Z)
  {f g : Z → ℝ}

/-- Uncentered quadratic mean. -/
def rms (f : Z → ℝ) := √(p.E fun z => (f z)^2)

/-- The root mean square of a nonnegative square root is the root of its mean. -/
lemma rms_root (h : ∀ z, 0 ≤ f z) :
    p.rms (fun z => √(f z)) = √(p.E f) := by
  simp only [rms,sq_sqrt (h _)]

/-- Pull a nonnegative scalar out of the root mean square. -/
lemma rms_scale {c : ℝ} (h : 0 ≤ c) (f : Z → ℝ) :
    p.rms (fun z => c*f z) = c*p.rms f := by
  simp only [rms,mul_pow,p.scale,sqrt_mul (sq_nonneg _),sqrt_sq h]

/-- Pull a nonnegative right multiplier out of the root mean square. -/
lemma rms_scale' {c : ℝ} (h : 0 ≤ c) (f : Z → ℝ) :
    p.rms (fun z => f z*c) = p.rms f*c := by
  simp only [rms,mul_pow,p.scale',sqrt_mul' _ (sq_nonneg _),sqrt_sq h]

/-- Root mean square respects pointwise bounds on nonnegative observables. -/
lemma rms_le (h : ∀ z, |f z| ≤ g z) : p.rms f ≤ p.rms g := by
  exact sqrt_le_sqrt (p.mono fun z => sq_le_sq.mpr ((h z).trans (le_abs_self _)))

/-- Triangle inequality for the root mean square. -/
lemma rms_add (f g : Z → ℝ) :
    p.rms (fun z => f z+g z) ≤ p.rms f+p.rms g := by
  refine p.triangle (fun z => sq_nonneg _) (fun z => sq_nonneg _) ?_
  intro z
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs]
  exact sq_le_sq.mpr ((abs_add_le _ _).trans (le_abs_self _))

/-- Lift a pointwise square-root bound to the root mean square. -/
lemma lift_root (hf : ∀ z, 0 ≤ f z) (h : ∀ z, √(f z) ≤ g z) :
    √(p.E f) ≤ p.rms g := by
  rw [← p.rms_root hf]
  exact p.rms_le fun z => by rw [abs_of_nonneg (sqrt_nonneg _)]; exact h z

/-- Average a pointwise two-root estimate. -/
lemma lift_add {u v : Z → ℝ} (h : ∀ z, √(f z) ≤ √(u z)+√(v z))
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) :
    √(p.E f) ≤ √(p.E u)+√(p.E v) :=
  p.triangle hu hv fun z => (sqrt_le_iff.mp (h z)).2

end

/-! Compose quadratic-mean estimates
without squaring intermediate sums (sec:direct). -/
open Real
set_option maxHeartbeats 600000

variable {Z : Type} [Fintype Z] {p : Draw Z} {f g u : Z → ℝ} {x y c : ℝ}

/-- A certificate for the quadratic mean of a scalar term in a stack. -/
def Pays (p : Draw Z) (f : Z → ℝ) (x : ℝ) := p.rms f ≤ x

namespace Pays

/-- The root mean square of a square root pays exactly its root expectation. -/
lemma root (p : Draw Z) (h : ∀ z, 0 ≤ f z) :
    p.Pays (fun z => √(f z)) (√(p.E f)) := (p.rms_root h).le

/-- Enlarge the allowed root mean square cost. -/
lemma cost (h : p.Pays f x) (h' : x ≤ y) : p.Pays f y := le_trans h h'

/-- Add payments using the triangle inequality. -/
lemma add (h : p.Pays f x) (h' : p.Pays g y) :
    p.Pays (fun z => f z+g z) (x+y) := (p.rms_add f g).trans (add_le_add h h')

/-- Scale the payment by a nonnegative factor. -/
lemma scale (h : p.Pays f x) (hc : 0 ≤ c) :
    p.Pays (fun z => c*f z) (c*x) := by
  rw [Pays,p.rms_scale hc]
  exact mul_le_mul_of_nonneg_left h hc

/-- Divide the payment by a positive constant. -/
lemma divide (h : p.Pays f x) (hc : 0 ≤ c) :
    p.Pays (fun z => f z/c) (x/c) := by
  simp only [div_eq_mul_inv,Pays,p.rms_scale' (inv_nonneg.mpr hc)]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc)

/-- A pointwise root bound passes through a root mean square payment. -/
lemma covers (h : p.Pays f x) (hu : ∀ z, 0 ≤ u z) (he : ∀ z, √(u z) ≤ f z) :
    √(p.E u) ≤ x := (p.lift_root hu he).trans h

/-- Obtain a scaled root payment from a pointwise squared inequality. -/
lemma scaled (p : Draw Z) (hc : 0 ≤ c)
    (hf : ∀ z, 0 ≤ f z) (h : ∀ z, f z ≤ c*g z) :
    p.Pays (fun z => √(f z)) (√c*√(p.E g)) := by
  have e := sqrt_le_sqrt (p.mono h)
  rw [p.scale,sqrt_mul hc] at e
  exact (root p hf).cost e

end Pays

end MIPStar.GapFormal.Signal.Draw
