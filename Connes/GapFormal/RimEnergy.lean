import Connes.GapFormal.RimPool

/-! costincidence.tex. Choose the next set by deterministic averaging. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- Squared positive excess of a label's usage (sec:incidence). -/
def energy (x : ℝ) : ℝ := (max x 0)^2

/-- Bound the energy after one increment of size at most one (sec:incidence). -/
lemma energy_le (x r : ℝ) (a : -1 ≤ r) (b : r ≤ 1) :
    energy (x+r) ≤ energy x + 2 * max x 0 * r + 1 := by
  unfold energy
  have h : max (x+r) 0 ≤ max x 0 + r ∨ max (x+r) 0 = 0 := by
    rcases le_total (x+r) 0 with z|z
    · exact Or.inr (max_eq_right z)
    · rw [max_eq_left z]
      exact Or.inl (add_le_add_left (le_max_left _ _) _)
  have k := mul_nonneg (by linarith : 0 ≤ 1+r) (by linarith : 0 ≤ 1-r)
  rcases h with h|h
  · nlinarith only [k,pow_le_pow_left₀ (le_max_right _ _) h 2]
  · rw [h]
    nlinarith only [k,sq_nonneg (max x 0+r)]

/-- Indicator that a candidate contains the chosen label (sec:incidence). -/
def hit (i : Label) (t : Places) : ℝ := if i ∈ t then 1 else 0

/-- Average the energy increment for one label over the remaining candidates (sec:incidence). -/
lemma one_slot (S : Finset Places) (h : S ⊆ pool) (d : 199*pool.card ≤ 200*S.card)
    (i : Label) (x : ℝ) : (∑ t ∈ S, energy (x+(hit i t-p))) ≤
      ∑ _t ∈ S, (energy x+1) := by
  calc
    _ ≤ ∑ t ∈ S, (energy x+1 + (2 * max x 0)*(hit i t-p)) := by
      refine sum_le_sum fun t _ => ?_
      rw [add_right_comm (energy x)]
      apply energy_le <;> unfold hit p <;> split <;> norm_num
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (le_max_right _ _)) (mass S h d i))

/-- Choose a candidate adding at most 296 to the total energy (sec:incidence). -/
lemma select (S : Finset Places) (h : S ⊆ pool) (d : 199*pool.card ≤ 200*S.card)
    (x : Label → ℝ) :
    ∃ t ∈ S, ∑ i, energy (x i+(hit i t-p)) ≤ (∑ i, energy (x i)) + 296 := by
  have k := positive
  refine exists_le_of_sum_le (card_pos.mp (Nat.pos_of_mul_pos_left (show 0 < 200*S.card from
    lt_of_lt_of_le (Nat.mul_pos (by decide) k) d) : 0 < S.card)) ?_
  rw [sum_comm]
  refine (sum_le_sum fun i _ => one_slot S h d i (x i)).trans_eq ?_
  rw [sum_comm]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_ofNat]

#print axioms select
end MIPStar.GapFormal.ScalePrice.Incidence
