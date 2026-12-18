module

public import Connes.ATCutTwirl.Commutator

@[expose] public section
/-!
# Uniform control by twice the mean square

Average the commutator estimate against the frame on the commutant.
The bicommutant identity identifies the resulting quadratic form with
the original approximation error.
-/
namespace MIPStar.Connes.ATCutTwirl
open Matrix Microstate ConnesALT ConnesRound Block Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A : Alg d} {a v : M d}

theorem deviation (F : Frame A) (hv : v ∈ unitary (M d)) (ha : a ∈ A) (hn : ‖a‖ ≤ 1) :
    err A v a ≤ 2*F.D v := by
  obtain ⟨G⟩ := exists_frame (complement A)
  let Q := fun (x y : M d) => q (conjBy v x*y-y*conjBy v x)
  have avg (x : M d) : (∑ j, G.w j * Q x (G.u j)) = 2 * err A v x := by
    unfold Q
    rw [average,bicommutant,err]
  have step (j : G.J) : Q a (G.u j) ≤ 2 * ∑ i, F.w i * Q (F.u i) (G.u j) := by
    unfold Q
    simp only [ATCutTwirl.transpose _ _ hv]
    refine (all_le F ha hn _).trans ?_
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun _ _ => congrArg (_ * ·) (flip _ _)
  have h := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (step j) (G.pos j)
  rw [avg] at h
  have he : ∑ j, G.w j*(2 * ∑ i, F.w i * Q (F.u i) (G.u j)) = 4 * F.D v := by
    simp only [mul_left_comm (G.w _) (2:ℝ),←Finset.mul_sum]
    simp only [Finset.mul_sum _ _ (G.w _),mul_left_comm (G.w _) (F.w _)]
    rw [sum_comm]
    simp only [← Finset.mul_sum _ _ (F.w _),avg,mul_left_comm (F.w _) (2:ℝ),←Finset.mul_sum,Frame.D]
    ring
  linarith only [he,h]

end
end MIPStar.Connes.ATCutTwirl
