module

public import Connes.Accel.Cost

@[expose] public section
/-! Cost of all simultaneous tests in ten phases of 512 blocks. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Crown.Grid Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n : ℕ} {B : Base d} {D : CMatrix d} {ε θ : ℝ}

theorem bill_bound (h : Basic B D ε) (n : ℕ) :
    bill B D n ≤ 2^15*((n:ℝ)+1)*ε^2 := by
  have ht := cost_upper (cost_sup B.shears D h.moveShears)
  have hp := cost_upper (cost_sup B.powers D h.movePowers)
  have hr := pow_le_pow_left₀ (disp_pos _ _) h.r 2
  have hn := Nat.cast_nonneg (α:=ℝ) n
  unfold bill
  linarith only [mul_le_mul_of_nonneg_left ht hn,mul_le_mul_of_nonneg_left hp hn,hr,
    mul_nonneg hn (sq_nonneg ε),sq_nonneg ε]

theorem count :
    (Fintype.card (Place (2^21) 5120):ℝ) *
      (2*(2^34*(2048*12))^2 + 8*(5121*(2^15*(2^21+1)*(2048*12)^2))) ≤ 2^157 := by
  simp only [Place,Track,Slot,ShiftSlot,RootSOS.Witness.Site,RootSOS.Witness.Idx,F,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  norm_num

theorem charge_bound [NeZero d] (h : Basic B D (2048*(12*θ))) (hd : IsSelfAdjoint D) :
    charge B (2^21) 5120 (D^2) ≤ 2^157 * θ^2 := by
  apply (charge_cost h.tested hd _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right count (sq_nonneg θ))
  rw [mul_assoc (Fintype.card _ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have t := bill_bound h (2^21)
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  rw [Nat.cast_ofNat]
  linarith only [t]

#print axioms charge_bound
end MIPStar.Connes.Accel
