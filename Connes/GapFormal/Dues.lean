import Connes.GapFormal.Cutoff

/-! Dinur/paper/costprices.tex eq:singleweighted and costproduct.tex eq:support.
Keep measured and independent entropy charges distinct until all matching
branches, fresh coordinates and exposed subsets have been combined. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Real Connes.Dinur.Transfer
set_option maxHeartbeats 1000000

/-- Combine two square-root inequalities by the Euclidean triangle inequality
(eq:singleweighted). -/
private lemma roots_add {x y z u v w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (a : √x ≤ √y + √z) (b : √u ≤ √v + √w) :
    √(x+u) ≤ √(y+v) + √(z+w) := by
  have h : √y*√z + √v*√w ≤ √(y+v)*√(z+w) := by
    apply le_of_sq_le_sq _ (by positivity)
    have t := sq_nonneg (√y*√w - √v*√z)
    rw [sub_sq,mul_pow,mul_pow,sq_sqrt hy,sq_sqrt hw,sq_sqrt hv,sq_sqrt hz] at t
    rw [add_sq,mul_pow,mul_pow,mul_pow,sq_sqrt hy,sq_sqrt hz,sq_sqrt hv,sq_sqrt hw,
      sq_sqrt (add_nonneg hy hv),sq_sqrt (add_nonneg hz hw)]
    linarith only [t]
  have c := pow_le_pow_left₀ (sqrt_nonneg _) a 2
  have d := pow_le_pow_left₀ (sqrt_nonneg _) b 2
  rw [sq_sqrt hx,add_sq,sq_sqrt hy,sq_sqrt hz] at c
  rw [sq_sqrt hu,add_sq,sq_sqrt hv,sq_sqrt hw] at d
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (add_nonneg hx hu),add_sq,sq_sqrt (add_nonneg hy hv),sq_sqrt (add_nonneg hz hw)]
  linarith only [c,d,h]

/-- A contribution to the stack with loss L, entropy budget D, and mass P under the mean of the
two changed marginal laws. Here y is the squared norm of the common vector and P-y is the
independent-component variation (eq:singleweighted). -/
def Dues (r : Rates) (a : Price) (L D P : ℝ) : Prop :=
  ∃ e f y : ℝ, 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ y ∧ e+f ≤ D ∧ 0 ≤ a.h*L+a.t*e ∧
    √(r.gap*y) ≤ √(a.h*L+a.t*e) + √(r.b2*f) ∧ r.gap*(P-y) ≤ r.extra*f

namespace Dues
variable {r : Rates} {a : Price} {l d p k c q : ℝ}

/-- A zero-mass branch can use zero charges (eq:singleweighted). -/
theorem zero : Dues r a 0 0 0 := by
  exact ⟨0,0,0, by simp⟩

/-- Orthogonal direct sum of two contributions (eq:singleweighted). -/
theorem add (h : Dues r a l d p) (h' : Dues r a k c q) :
    Dues r a (l+k) (d+c) (p+q) := by
  obtain ⟨e,f,y,he,hf,hy,hd,hx,hc,hw⟩ := h
  obtain ⟨i,j,z,hi,hj,hz,hd',hx',hc',hw'⟩ := h'
  have t : a.h*(l+k)+a.t*(e+i) = (a.h*l+a.t*e)+(a.h*k+a.t*i) := by ring
  refine ⟨e+i,f+j,y+z,add_nonneg he hi,add_nonneg hf hj,add_nonneg hy hz,
    by linarith only [hd,hd'], (add_nonneg hx hx').trans_eq t.symm,?_,by linarith only [hw,hw']⟩
  rw [t, mul_add, mul_add r.b2]
  exact roots_add (mul_nonneg r.gd hy) hx (mul_nonneg r.bd hf)
    (mul_nonneg r.gd hz) hx' (mul_nonneg r.bd hj) hc hc'

/-- Multiplying a branch probability by a nonnegative scalar (eq:singleweighted). -/
theorem scale (h : Dues r a l d p) (hc : 0 ≤ c) : Dues r a (c*l) (c*d) (c*p) := by
  obtain ⟨e,f,y,he,hf,hy,hd,hx,ht,hw⟩ := h
  have t : a.h*(c*l) + a.t*(c*e) = c*(a.h*l+a.t*e) := by ring
  refine ⟨c*e,c*f,c*y,mul_nonneg hc he,mul_nonneg hc hf,mul_nonneg hc hy,?_,?_,?_,?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hd hc
  · rw [t]
    exact mul_nonneg hc hx
  · rw [t, mul_left_comm r.gap, mul_left_comm r.b2, sqrt_mul hc, sqrt_mul hc, sqrt_mul hc,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)
  · rw [← mul_sub,mul_left_comm r.gap,mul_left_comm r.extra]
    exact mul_le_mul_of_nonneg_left hw hc

/-- An admissible allocation remains valid under a larger cost allowance (eq:singleweighted). -/
theorem increase (h : Dues r a l d p) (h' : d ≤ c) : Dues r a l c p := by
  obtain ⟨e,f,y,he,hf,hy,hd,rest⟩ := h
  exact ⟨e,f,y,he,hf,hy,hd.trans h',rest⟩

/-- Sum admissible allocations over a finite set of branches (eq:singleweighted). -/
theorem sum {I : Type} (s : Finset I) {l d p : I → ℝ}
    (h : ∀ i ∈ s, Dues r a (l i) (d i) (p i)) :
    Dues r a (∑ i ∈ s, l i) (∑ i ∈ s, d i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

/-- The charged stack gives the actual TrialCost.Trial used for a cut (eq:singleweighted). -/
theorem trial {m u v : ℝ} (h : Dues r a (u-v) d p)
    (cov : m*(u-p)^2 ≤ r.var*(u*(1-u))) (hm : 0 ≤ m)
    (ent : m*d ≤ 2*(-u*log u)) : Nonempty (Trial r a u v m) := by
  obtain ⟨e,f,y,he,hf,hy,hd,_,ht,hw⟩ := h
  exact ⟨⟨e,f,y,p-y,he,hf,hy,ht,hw,by rwa [show u-y-(p-y) = u-p by ring],
    (mul_le_mul_of_nonneg_left hd hm).trans ent⟩⟩

#print axioms add
#print axioms scale
#print axioms sum
#print axioms trial
end Dues
end MIPStar.GapFormal.Signal
