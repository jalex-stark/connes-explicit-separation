module

public import Connes.Accel.Source
public import Connes.Accel.Cost

@[expose] public section
/-! Explicit aggregate cost of all weighted tests with ten phases.
The factor 720 is 24² + 12² for the powers and the shears. -/
namespace MIPStar.Connes.Accel.Raw
open ThomGame.Analysis Crown Crown.Grid Weighted

variable {d : ℕ} {B : Base d} {D : CMatrix d} {ε θ : ℝ}

theorem bill_bound (h : Raw B D ε) (n : ℕ) :
    bill B D n ≤ (720*(n:ℝ)+2)*ε^2 := by
  have ht := cost_upper (cost_sup B.shears D h.moveShears)
  have hp := cost_upper (cost_sup B.powers D h.movePowers)
  have hr := pow_le_pow_left₀ (disp_pos _ _) h.r 2
  have hn := Nat.cast_nonneg (α:=ℝ) n
  unfold bill
  linarith only [mul_le_mul_of_nonneg_left ht hn,mul_le_mul_of_nonneg_left hp hn,hr]

theorem count :
    (Fintype.card (Place (2^21) 5120):ℝ) *
      (2*(10500000*2)^2 + 8*(5121*((720*2^21+2)*2^2))) ≤ 2^109 := by
  simp only [Place,Track,Slot,ShiftSlot,RootSOS.Witness.Site,RootSOS.Witness.Idx,F,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  norm_num

theorem charge_bound [NeZero d] (h : Raw B D (2*θ)) (hd : IsSelfAdjoint D) :
    charge B (2^21) 5120 (D^2) ≤ 2^109 * θ^2 := by
  apply (charge_cost h.tested hd _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right count (sq_nonneg θ))
  rw [mul_assoc (Fintype.card _ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have t := h.bill_bound (2^21)
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  rw [Nat.cast_ofNat]
  linarith only [t]

#print axioms charge_bound
end MIPStar.Connes.Accel.Raw
