import Connes.GapFormal.Frobenius

/-! Dinur/paper/costdirect.tex and costcoherent.tex.
Common root-mean-square operations for finite sums and laws. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Real Finset
set_option maxHeartbeats 1000000

variable {T : Type} [Fintype T] {f g h : T → ℝ}

/-- Sum pointwise product bounds using Cauchy's inequality (sec:direct). -/
lemma sum_cs (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hu : ∀ z, h z ≤ √(f z)*√(g z)) :
    ∑ z, h z ≤ √(∑ z, f z)*√(∑ z, g z) :=
  (sum_le_sum fun z _ => hu z).trans (sum_sqrt_mul_sqrt_le univ hf hg)

/-- Triangle inequality for square roots of finite sums (sec:direct). -/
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

/-- Average a product bound using Cauchy's inequality (sec:direct). -/
theorem cs (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hu : ∀ z, h z ≤ √(f z)*√(g z)) :
    p.E h ≤ √(p.E f)*√(p.E g) := by
  apply sum_cs (fun z => mul_nonneg (p.pos z) (hf z)) (fun z => mul_nonneg (p.pos z) (hg z))
  intro z
  rw [sqrt_mul (p.pos z),sqrt_mul (p.pos z),mul_mul_mul_comm,mul_self_sqrt (p.pos z)]
  exact mul_le_mul_of_nonneg_left (hu z) (p.pos z)

/-- Triangle inequality for root mean squares under a draw (sec:direct). -/
theorem triangle (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hu : ∀ z, h z ≤ (√(f z)+√(g z))^2) :
    √(p.E h) ≤ √(p.E f)+√(p.E g) := by
  apply sum_triangle (fun z => mul_nonneg (p.pos z) (hf z))
    (fun z => mul_nonneg (p.pos z) (hg z))
  intro z
  rw [sqrt_mul (p.pos z),sqrt_mul (p.pos z),← mul_add,mul_pow,sq_sqrt (p.pos z)]
  exact mul_le_mul_of_nonneg_left (hu z) (p.pos z)

/-- Cauchy inequality over a finite family and an outer draw (sec:direct). -/
theorem stack_cs {A : Type} [Fintype A] {f g h : T → A → ℝ}
    (hf : ∀ z i, 0 ≤ f z i) (hg : ∀ z i, 0 ≤ g z i)
    (hu : ∀ z i, h z i ≤ √(f z i)*√(g z i)) :
    p.E (fun z => ∑ i, h z i) ≤
      √(p.E (fun z => ∑ i, f z i))*√(p.E (fun z => ∑ i, g z i)) :=
  p.cs (fun z => sum_nonneg fun i _ => hf z i) (fun z => sum_nonneg fun i _ => hg z i)
    (fun z => sum_cs (hf z) (hg z) (hu z))

end Draw
#print axioms sum_triangle
#print axioms Draw.triangle
#print axioms Draw.stack_cs
end MIPStar.GapFormal.Signal
