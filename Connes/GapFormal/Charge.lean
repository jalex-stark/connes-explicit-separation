import Connes.GapFormal.Prices

/-! Dinur/paper/costmoving.tex and costprices.tex. Certify the logarithmic
image prices using rational lower bounds for the exponential. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Image Real Finset
set_option maxHeartbeats 1500000

/-- One penalty covers x units of full and y units of projected movement (sec:moving). -/
structure Charge (x y T : ℝ) : Prop where
  pos : 0 < x
  cost : x < T
  projected : 0 < y
  fee : (T * log (T/(T-x))-x)*y ≤ x^2

namespace Charge
variable {x y T : ℝ}

/-- An exponential partial sum, for exact arithmetic including the endpoints (sec:moving). -/
def partialExp (e : ℝ) (n : ℕ) := ∑ i ∈ range n, e^i / (i.factorial : ℝ)

/-- e may be rounded down. No floating-point calculation enters the proof (sec:moving). -/
theorem check (e : ℝ) (n : ℕ) (hx : 0 < x) (hy : 0 < y) (hT : x < T)
    (he : 0 ≤ e) (hu : (T*e-x)*y ≤ x^2)
    (hl : T ≤ (T-x)*partialExp e n) : Charge x y T := by
  have h₁ := sub_pos.mpr hT
  have h₂ := hx.trans hT
  have h : log (T/(T-x)) ≤ e := by
    rw [log_le_iff_le_exp (by positivity)]
    exact ((div_le_iff₀' h₁).mpr hl).trans (sum_le_exp_of_nonneg he n)
  exact ⟨hx,hT,hy,(mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left h h₂.le) (le_refl x)) hy.le).trans hu⟩

/-- Turn a certified scalar charge into a penalty at one spectral node (sec:moving). -/
def node (h : Charge x y T) : Penalty := ⟨T,x,h.pos.le,h.cost⟩

/-- A certified penalty in the simultaneous price family pays the required costs (sec:moving). -/
theorem funds {J : Type} {price : J → Penalty} (h : Charge x y T)
    (hm : h.node ∈ Set.range price) : Funds price x y T := by
  obtain ⟨i,hi⟩ := hm
  refine ⟨i,?_⟩
  rw [hi]
  refine ⟨le_rfl,le_rfl,h.projected.le,?_⟩
  simp only [node,Penalty.fee,if_neg h.pos.ne',div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos h.pos _)).mpr ((by rw [one_mul]; exact h.fee))

end Charge

/-- Bound the square of a two-root sum by a certified scalar ceiling (sec:moving). -/
lemma sum_root_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 ≤ z-x-y) (e : 4*x*y ≤ (z-x-y)^2) : (√x+√y)^2 ≤ z := by
  have he : 2*√x*√y ≤ z-x-y := by
    apply le_of_sq_le_sq _ h
    rw [mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hy]
    linarith only [e]
  rw [add_sq,sq_sqrt hx,sq_sqrt hy]
  linarith only [he]

#print axioms Charge.check
#print axioms Charge.funds
#print axioms sum_root_bound
end MIPStar.GapFormal.Moving
