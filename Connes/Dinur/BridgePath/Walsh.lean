import Connes.Dinur.BridgePath.Geometry

/-! Scalar Walsh orthogonality and the average of the twisted endpoints. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

variable {U : Type} [Fintype U] [AddCommGroup U]

theorem parity_mean_zero {f : U → Bool} (hf : Parity f) (h : ∃ x, f x = true) :
    (∑ u, unif u * sgn (f u)) = 0 := by
  calc
    _ = (∑ u : U, unif u) - 2 * freq unif f := by
      rw [freq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases ht : f u = true <;> simp [sgn, ht]
      ring
    _ = 0 := by rw [unif_total, parity_half hf h]; norm_num

theorem walsh_rows [DecidableEq U] (H : Twist U) (hinj : Function.Injective H.bit) (r q : U) :
    (∑ u, unif u * (sgn (H.bit r u) * sgn (H.bit q u))) = if r = q then 1 else 0 := by
  by_cases he : r = q
  · subst q
    have hs (p : Bool) : sgn p * sgn p = 1 := by cases p <;> simp [sgn]
    simp only [hs, mul_one, unif_total, if_true]
  rw [if_neg he]
  have off : ∃ u, (H.bit r u ^^ H.bit q u) = true := by
    by_contra h
    apply he
    apply hinj
    funext u
    have hc : (H.bit r u ^^ H.bit q u) ≠ true := fun h' => h ⟨u,h'⟩
    revert hc
    cases H.bit r u <;> cases H.bit q u <;> simp
  simpa only [sgn_xor] using parity_mean_zero ((H.right r).xor (H.right q)) off

theorem scalar_walsh (H : Twist U) (hsym : ∀ u w, H.bit u w = H.bit w u)
    (hinj : Function.Injective H.bit) (s t y x : U) :
    (∑ w, unif w * ∑ u, unif u * (sgn (H.bit u w) *
      ((sgn (H.bit u s) * sgn (H.bit w t)) * (sgn (H.bit w y) * sgn (H.bit u x))))) =
      (Fintype.card U : ℝ)⁻¹ * sgn (H.bit s t) * (sgn (H.bit s y) * sgn (H.bit t x)) *
        sgn (H.bit y x) := by
  classical
  have add (a b c : U) : sgn (H.bit (a+b) c) = sgn (H.bit a c) * sgn (H.bit b c) := by
    have h : H.bit (a+b) c = (H.bit a c ^^ H.bit b c) := H.left c a b
    rw [h, sgn_xor]
  have split (w u : U) :
      unif u * (sgn (H.bit u w) * ((sgn (H.bit u s) * sgn (H.bit w t)) *
        (sgn (H.bit w y) * sgn (H.bit u x)))) =
      (unif u * (sgn (H.bit w u) * sgn (H.bit (s+x) u))) *
        (sgn (H.bit w t) * sgn (H.bit w y)) := by
    rw [hsym u w, hsym u s, hsym u x, add]
    ring
  simp only [split, ← Finset.sum_mul, walsh_rows H hinj]
  rw [Finset.sum_eq_single (s+x)]
  · rw [if_pos rfl, one_mul, add, add, hsym x t, hsym x y, unif]
    ring
  · intro w _ hw
    rw [if_neg hw, zero_mul, mul_zero]
  · simp

#print axioms walsh_rows
#print axioms scalar_walsh
end MIPStar.Connes.Dinur.BridgePath
