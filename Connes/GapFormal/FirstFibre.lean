import Connes.GapFormal.FirstWitness

/-! costfirst.tex. Uniform field functionals for the weights and prefix hash. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)


variable {I : Type} [Fintype I] [DecidableEq I]
omit [CharP F 2] [Algebra (ZMod 2) F]

/-- A random linear functional is uniform on a nonzero vector (sec:intermediate). -/
lemma linear_uniform {v : I → F} (h : v ≠ 0) (u : F → ℝ) :
    (Draw.uniform (I → F)).E (fun a => u (Power.linear a v)) = (Par).E u := by
  refine Lists.push (fun a => Power.linear a v) ?_ ?_ u
  · intro a b
    simp only [Power.linear,Pi.add_apply,add_mul,sum_add_distrib]
  obtain ⟨i,h⟩ := Function.ne_iff.mp h
  change v i ≠ 0 at h
  intro y
  refine ⟨fun j => if j = i then y/v i else 0,?_⟩
  simp only [Power.linear,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,div_mul_cancel₀ _ h]

/-- Compute the chance that a random linear functional hits a fixed target (sec:intermediate). -/
lemma linear_hit (q : Fintype.card F = 2^18) {v : I → F} (h : v ≠ 0) :
    (Draw.uniform (I → F)).E (fun a => if Power.linear a v = 0 then 1 else 0) = 1/262144 := by
  rw [linear_uniform h (fun y => if y = 0 then 1 else 0)]
  simp [Draw.E,Draw.uniform,q]

/-- Distinct vectors collide under a random linear functional with probability one over the field
size (sec:intermediate). -/
lemma linear_collision (q : Fintype.card F = 2^18) {v w : I → F} (h : v ≠ w) :
    (Draw.uniform (I → F)).E (fun a => if Power.linear a v = Power.linear a w then 1 else 0) =
    1/262144 := by
  have k := linear_hit q (sub_ne_zero.mpr h)
  simpa only [Power.linear,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero] using k

/-- Bound the fraction of roots of a nonzero function of bounded degree (sec:intermediate). -/
lemma zero_bound {n : ℕ} (q : Fintype.card F = 2^18) {f : F → F}
    (h : Degree n f) {a : F} (k : f a ≠ 0) :
    (Par).E (fun t => if f t = 0 then 1 else 0) ≤ n/262144 := by
  obtain ⟨p,b,r⟩ := h
  have i : p ≠ 0 := by
    intro i
    rw [← r,i,Polynomial.eval_zero] at k
    contradiction
  simp only [Draw.E,Draw.uniform,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [q,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num,div_eq_inv_mul]
  have z := Wire.root_set i b
  simp only [r] at z
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by positivity)

#print axioms linear_collision
#print axioms zero_bound
end MIPStar.GapFormal.ScalePrice.First
