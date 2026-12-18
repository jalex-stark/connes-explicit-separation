module

public import Connes.Weighted.Travel

@[expose] public section
/-! Explicit cost of the part of a trajectory ending at any of the
local tests. The full length is at most 4 · 4096 blocks. -/
namespace MIPStar.Connes.Weighted

open Crown ThomGame.Analysis FiveSharp

variable {d n k : ℕ} {D X : CMatrix d} {r ε : ℝ} {B : Base d}

theorem Basic.track_cost (h : Basic B D ε) (hn : n ≤ 2^26)
    (p : Travel D r X) (j : Track n) :
    Travel D (r + 2^36*ε) (track B j X) := by
  rcases j with ⟨i,j⟩
  have hj : (j.val:ℝ) ≤ 2^26 := by
    exact_mod_cast (Nat.le_of_lt_succ j.isLt).trans hn
  have hN : (n:ℝ) ≤ 2^26 := by exact_mod_cast hn
  have m := mul_le_mul_of_nonneg_right hj h.pos
  have u := mul_le_mul_of_nonneg_right hN h.pos
  fin_cases i
  · exact (p.path h.moveShears j.val).mono (by linarith only [m,h.pos])
  · exact (p.path h.movePowers j.val).mono (by linarith only [m,h.pos])
  · exact (((p.path h.moveShears n).rotate h.r).path h.movePowers j.val).mono
      (by linarith only [m,u,h.pos])

theorem Basic.block_cost (h : Basic B D ε) (hn : n ≤ 2^26)
    (p : Travel D r X) (k : ℕ) :
    Travel D (r + k*(2^36*ε)) ((block B n ^ k) X) := by
  induction k with
  | zero =>
    simpa only [pow_zero, Module.End.one_apply, Nat.cast_zero, zero_mul, add_zero] using p
  | succ k ih =>
    rw [pow_succ' (block B n), Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact h.track_cost hn ih (2,Fin.last n)

/-- All slots in the complete family of trajectories. -/
abbrev Place (n k : ℕ) := Fin (k+1) × Track n × Slot

noncomputable def checkPrice (B : Base d) (w : Place n k) : CMatrix d →ₗ[ℝ] ℝ :=
  let t := tests B w.2.2
  (price t.1 t.2).comp ((track B w.2.1 * (block B n ^ w.1.val)).restrictScalars ℝ)

theorem checkPrice_eq (B : Base d) (w : Place n k) (X : CMatrix d) :
    checkPrice B w X = price (tests B w.2.2).1 (tests B w.2.2).2
      (track B w.2.1 ((block B n ^ w.1.val) X)) := rfl

theorem Basic.check_bound (h : Basic B D ε) (hn : n ≤ 2^26) (hk : k ≤ 2^14)
    (hd : IsSelfAdjoint D) (w : Place n k) :
    checkPrice B w (D^2) ≤ (2^54 * ε)^2 := by
  rw [checkPrice_eq]
  let t := tests B w.2.2
  have j := h.track_cost hn (h.block_cost hn (Travel.start hd) w.1.val) w.2.1
  have v : WeightedNear D (2^34*ε) t.1 t.2 := tested_iff.mp h.tested w.2.2
  unfold WeightedNear at v
  have hw : (w.1.val:ℝ) ≤ 2^14 := by
    exact_mod_cast (Nat.le_of_lt_succ w.1.isLt).trans hk
  apply (j.le t.1 t.2).trans
  apply pow_le_pow_left₀ (add_nonneg (hsNorm_nonneg _) (mul_nonneg (by norm_num) j.pos))
  linarith only [v, mul_le_mul_of_nonneg_right hw h.pos, h.pos]

theorem place_card (hn : n ≤ 2^26) (hk : k ≤ 2^14) :
    Fintype.card (Place n k) ≤ 2^69 := by
  simp only [Place,Track,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul (Nat.succ_le_succ hk)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hn)) slot_card)).trans (by decide)

#print axioms Basic.check_bound
#print axioms place_card
end MIPStar.Connes.Weighted
