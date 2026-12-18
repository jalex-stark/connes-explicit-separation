module

public import Connes.Inset.Heights

@[expose] public section
/-!
# Summing the conditional estimates

As in Block.Global average over all central signs and select one sign.
This gives coefficients 17/8 for the test cost and one for the conditional
second moment. The center choice uses the continuous smooth statistic.
-/
namespace MIPStar.Connes.Inset

open Matrix Microstate ConnesALT ConnesRound Block Finset
open ConnesDrift (drop)
open scoped Classical BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} (Q : Resolution B) {F : Frame A} (W : Weights F)

theorem centered : ∃ c : Q.I → ℝ, ∀ k, Block.ip (Q.p k) (stat W (c k)) = 0 := by
  have h (k : Q.I) : ∃ t : ℝ, Block.ip (Q.p k) (stat W t) = 0 := by
    obtain ⟨t,ht⟩ := centre (m Q W k) W.height (fun i => q_pos _)
    refine ⟨t,?_⟩
    rw [stat,W.res.diag_ip]
    simp only [← W.res.overlap_ip Q]
    exact ht
  choose c hc using h
  exact ⟨c,hc⟩

variable {Q} {v : M d} {ρ : ℝ} (h : SignedBound Q F v ρ)
include h
variable (WW : Weights F)

theorem gradient (c : Q.I → ℝ) :
    ∑ k, q (bracket (v * Q.p k) (stat WW (c k))) ≤ 8 * ρ^2 := by
  have he := sum_le_sum (s := univ) fun k _ => gradient_local Q WW h.preserves k (c k)
  rw [← Finset.mul_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h.down WW) (by norm_num))

theorem up (c : Q.I → ℝ) :
    ∑ k, cost WW (v * Q.p k) (fun i j => drop (WW.height j) (WW.height i)) ≤
      9/8 * ρ^2 + ∑ k, q (stat WW (c k) * Q.p k) := by
  have he := sum_le_sum (s := univ) fun k _ => reverse_local Q WW h.preserves k (c k)
  rw [sum_add_distrib, ← Finset.mul_sum] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (h.down WW) (by norm_num)) le_rfl)

/-- Select one actual sign vector for use in conjugating the reverse approximation back. -/
theorem reverse (c : Q.I → ℝ) :
    ∃ s, F.D (v * signed Q s)ᴴ ≤ 17/8 * ρ^2 + ∑ k, q (stat WW (c k) * Q.p k) := by
  obtain ⟨s,hs⟩ := choose_mean (fun s => F.D (v * signed Q s)ᴴ)
  refine ⟨s,hs.trans ?_⟩
  have he := expect_le_expect (s := univ) fun t _ => uphill_loss WW (h.unit t)
  rw [expect_add_distrib,sign_cost] at he
  have ht := expect_le univ_nonempty (fun t _ => h.bound t)
  exact he.trans ((add_le_add ht (up h WW c)).trans_eq (by ring))

end
end MIPStar.Connes.Inset
