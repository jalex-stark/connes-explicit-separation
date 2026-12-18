module

public import Connes.Weighted.Weight

@[expose] public section
/-! A sharper cost of the finite family of price tests. The total
number of blocks can be 12 · 384. Only their path lengths enter here. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Crown.Grid FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
variable {d n k : ℕ} {D X : CMatrix d} {B : Base d} {r ε θ : ℝ}

def blockLength (n : ℕ) : ℝ := 140*n+1
def totalLength (n k : ℕ) : ℝ := 2^34 + 2*((k:ℝ)+1)*blockLength n

theorem Basic.path_length (h : Basic B D ε) (p : Travel D r X) (j : Track n) :
    Travel D (r + blockLength n * ε) (track B j X) := by
  rcases j with ⟨i,j⟩
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have m := mul_le_mul_of_nonneg_right hj h.pos
  have u := mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) h.pos
  unfold blockLength
  fin_cases i
  · exact (p.path h.moveShears j.val).mono (by linarith only [m,u,h.pos])
  · exact (p.path h.movePowers j.val).mono (by linarith only [m,u,h.pos])
  · exact (((p.path h.moveShears n).rotate h.r).path h.movePowers j.val).mono
      (by linarith only [m,u,h.pos])

theorem Basic.full_length (h : Basic B D ε) (p : Travel D r X) (n k : ℕ) :
    Travel D (r + k * (blockLength n * ε)) ((block B n ^ k) X) := by
  induction k with
  | zero =>
    simpa only [pow_zero,Module.End.one_apply,Nat.cast_zero,zero_mul,add_zero] using p
  | succ k ih =>
    rw [pow_succ' (block B n), Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact h.path_length ih (2,Fin.last n)

theorem Basic.check_sharp (h : Basic B D ε) (hd : IsSelfAdjoint D)
    (w : Place n k) : checkPrice B w (D^2) ≤ (totalLength n k * ε)^2 := by
  rw [checkPrice_eq]
  let t := tests B w.2.2
  have j := h.path_length (h.full_length (Travel.start hd) n w.1.val) w.2.1
  have v : WeightedNear D (2^34*ε) t.1 t.2 := tested_iff.mp h.tested w.2.2
  unfold WeightedNear at v
  have hw : (w.1.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ w.1.isLt
  apply (j.le t.1 t.2).trans
  apply pow_le_pow_left₀ (add_nonneg (hsNorm_nonneg _) (mul_nonneg (by norm_num) j.pos))
  unfold totalLength
  have m : 0 ≤ blockLength n := by unfold blockLength; positivity
  linarith only [v, mul_le_mul_of_nonneg_right hw (mul_nonneg m h.pos)]

theorem total_coefficient :
    (Fintype.card (Place (2^22) 4608) : ℝ) *
      (totalLength (2^22) 4608 * (2048*12))^2 ≤ 2^174 := by
  simp only [Place,Track,Slot,ShiftSlot,RootSOS.Witness.Site,RootSOS.Witness.Idx,F,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  norm_num [totalLength,blockLength]

theorem Basic.charge_sharp (h : Basic B D (2048*(12*θ))) (hd : IsSelfAdjoint D) :
    charge B (2^22) 4608 (D^2) ≤ 2^174 * θ^2 := by
  rw [charge_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right total_coefficient (sq_nonneg θ))
  calc
    _ ≤ ∑ _w : Place (2^22) 4608, (totalLength (2^22) 4608 * (2048*(12*θ)))^2 :=
      sum_le_sum fun w _ => h.check_sharp hd w
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

#print axioms Basic.charge_sharp
end
end MIPStar.Connes.Weighted
