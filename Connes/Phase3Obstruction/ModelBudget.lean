import Connes.Phase3Obstruction.HalfPotential

/-! Apply the strengthened potential bound to the tracks of
Accel.Cost and to the translated probes of SmallBill. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
open AltPort Crown Weighted Accel Hinge
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
noncomputable section
variable {d n k : ℕ} [NeZero d] {D : CMatrix d} {B : Base d} {ε : ℝ}

def pathFee (B : Base d) (D : CMatrix d) (n : ℕ) : ℝ :=
  2*((n:ℝ)+1)*cost B.shears D + 2*disp B.r D^2 + 2*((n:ℝ)+1)*cost B.powers D

omit [NeZero d] in
theorem pathPos (B : Base d) (D : CMatrix d) (n : ℕ) : 0 ≤ pathFee B D n := by
  have u := cost_pos B.shears D
  have v := cost_pos B.powers D
  unfold pathFee
  positivity

omit [NeZero d] in
theorem pathSmall (u : Raw B D ε) (n : ℕ) :
    pathFee B D n ≤ (122*((n:ℝ)+1)+2)*ε^2 := by
  have h : 0 ≤ (n:ℝ)+1 := by positivity
  unfold pathFee
  linarith only [mul_le_mul_of_nonneg_left (Central.powerCost u) h,
    mul_le_mul_of_nonneg_left (Central.shearCost u) h,pow_le_pow_left₀ (disp_pos _ _) u.r 2,
    mul_nonneg h (sq_nonneg ε)]

theorem potTrack (B : Base d) (D X : CMatrix d) (w : Track n) :
    pot D (track B w X) ≤ pot D X + pathFee B D n := by
  rcases w with ⟨i,j⟩
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have ht := mul_le_mul_of_nonneg_right hj
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_pos B.shears D))
  have hp := mul_le_mul_of_nonneg_right hj
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_pos B.powers D))
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cost_pos B.shears D)
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cost_pos B.powers D)
  unfold pathFee
  fin_cases i
  · apply (heatCost B.shears D X j.val).trans
    linarith only [ht,b,cost_pos B.powers D,sq_nonneg (disp B.r D)]
  · apply (heatCost B.powers D X j.val).trans
    linarith only [hp,a,cost_pos B.shears D,sq_nonneg (disp B.r D)]
  · apply (heatCost B.powers D (rotateMap B.r (heat B.shears n X)) j.val).trans
    linarith only [hp,heatCost B.shears D X n,pot_rotate B.r D (heat B.shears n X)]

theorem potBlocks (B : Base d) (D : CMatrix d) (n k : ℕ) :
    pot D ((Weighted.block B n ^ k) D) ≤ k * pathFee B D n := by
  induction k with
  | zero => simp only [pow_zero,Module.End.one_apply,pot_start,Nat.cast_zero,zero_mul,le_refl]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ,add_mul,one_mul]
    exact (potTrack B D _ (2,Fin.last n)).trans (add_le_add_left ih _)

variable {i : ℕ}

theorem probeBudget (hi : i ≤ k) (B : Base d) (D : CMatrix d) (j : Fin 4) (t : Fin (n+1)) :
    pot D (probeAt B n i j t D) ≤
      (101/100*k+1:ℝ)*pathFee B D n + 202*disp (out B j) D^2 := by
  let X := (Weighted.block B n ^ i) D
  have a := Central.shiftBudget (out B j) D X (((sound_block B n).pow i).hs _)
  have u := (potBlocks B D n i).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (pathPos _ _ _))
  have b := potTrack B D (act (out B j) X) (1,t)
  change pot D (probeAt B n i j t D) ≤ pot D (act (out B j) X)+pathFee B D n at b
  change pot D X ≤ _ at u
  linarith only [u,a,b]

#print axioms probeBudget
#print axioms pathSmall
end
end MIPStar.Connes.Phase3Obstruction.Model
