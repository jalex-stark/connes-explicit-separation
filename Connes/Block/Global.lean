module

public import Connes.Block.Centers

@[expose] public section
/-! From the signed forward errors to total gradients and a reverse signed error. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound ConnesDrift Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} (Q : Resolution B) (F : Frame A)

/-- Uniform bound on the conjugations after inserting central signs. -/
structure SignedBound (v : M d) (ρ : ℝ) : Prop where
  preserves : Preserves Q v
  bound : ∀ s, F.D (v * signed Q s) ≤ ρ ^ 2

namespace SignedBound

variable {Q F} {v : M d} {ρ : ℝ} (h : SignedBound Q F v ρ)

include h

theorem unit (s : Q.I → Bool) : v * signed Q s ∈ unitary (M d) :=
  mul_mem h.preserves.unit (signed_unit Q s).2

variable (W : Weights F)

theorem down :
    ∑ k, cost W (v * Q.p k) (fun i j => drop (W.height i) (W.height j)) ≤ ρ^2 := by
  rw [← sign_cost]
  exact expect_le univ_nonempty fun s _ => (downhill_loss W (h.unit s)).trans (h.bound s)

theorem gradient (c : Q.I → ℝ) :
    ∑ k, q (bracket (v * Q.p k) (H W (c k))) ≤ 12 * ρ^2 := by
  have he := sum_le_sum (s := univ) fun k _ => gradient_local Q W h.preserves k (c k)
  rw [← Finset.mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h.down W) (by norm_num))

theorem up (c : Q.I → ℝ) :
    ∑ k, cost W (v * Q.p k) (fun i j => drop (W.height j) (W.height i)) ≤
      3 * ρ^2 + 2 * ∑ k, q (H W (c k) * Q.p k) := by
  have he := sum_le_sum (s := univ) fun k _ => reverse_local Q W h.preserves k (c k)
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (h.down W) (by norm_num)) le_rfl)

/-- Select one actual sign vector for use in conjugating the reverse approximation back. -/
theorem reverse (c : Q.I → ℝ) :
    ∃ s, F.D (v * signed Q s)ᴴ ≤ 4 * ρ^2 + 2 * ∑ k, q (H W (c k) * Q.p k) := by
  obtain ⟨s,hs⟩ := choose_mean (fun s => F.D (v * signed Q s)ᴴ)
  refine ⟨s,hs.trans ?_⟩
  have he := expect_le_expect (s := univ) fun t _ => uphill_loss W (h.unit t)
  rw [expect_add_distrib,sign_cost] at he
  have ht := expect_le univ_nonempty (fun t _ => h.bound t)
  exact he.trans ((add_le_add ht (h.up W c)).trans_eq (by ring))

end SignedBound

#print axioms SignedBound.gradient
#print axioms SignedBound.reverse

end
end MIPStar.Connes.Block
