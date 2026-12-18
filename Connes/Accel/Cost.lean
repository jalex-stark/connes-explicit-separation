module

public import Connes.Accel.MixedPrice
public import Connes.Weighted.Bundle

@[expose] public section
/-! Total test cost. The contribution of each averaging step is
linear in its Dirichlet energy at D. The initial relation price is
charged once at each place, independent of its path length. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k : ℕ} [NeZero d] {D : CMatrix d} {B : Base d} {e : ℝ}

def bill (B : Base d) (D : CMatrix d) (n : ℕ) : ℝ :=
  n*(4*cost B.shears D) + 2*disp B.r D^2 + n*(4*cost B.powers D)

theorem pot_track (B : Base d) (D X : CMatrix d) (w : Track n) :
    pot D (track B w X) ≤ pot D X + bill B D n := by
  rcases w with ⟨i,j⟩
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have ht := mul_le_mul_of_nonneg_right hj
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_pos B.shears D))
  have hp := mul_le_mul_of_nonneg_right hj
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_pos B.powers D))
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cost_pos B.shears D)
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cost_pos B.powers D)
  unfold bill
  fin_cases i
  · apply (pot_heat B.shears D X j.val).trans
    linarith only [ht,b,sq_nonneg (disp B.r D)]
  · apply (pot_heat B.powers D X j.val).trans
    linarith only [hp,a,sq_nonneg (disp B.r D)]
  · apply (pot_heat B.powers D (rotateMap B.r (heat B.shears n X)) j.val).trans
    linarith only [hp,pot_heat B.shears D X n,pot_rotate B.r D (heat B.shears n X)]

theorem pot_blocks (B : Base d) (D : CMatrix d) (n k : ℕ) :
    pot D ((Weighted.block B n ^ k) D) ≤ k * bill B D n := by
  induction k with
  | zero => simp only [pow_zero,Module.End.one_apply,pot_start,Nat.cast_zero,zero_mul,le_refl]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ,add_mul,one_mul]
    exact (pot_track B D _ (2,Fin.last n)).trans (add_le_add_left ih _)

theorem point_cost (t : Tested B D e) (hd : IsSelfAdjoint D)
    (w : Place n k) :
    checkPrice B w (D^2) ≤ 2*e^2 + 8*((k+1:ℝ)*bill B D n) := by
  let a := tests B w.2.2
  let F := track B w.2.1 * (Weighted.block B n ^ w.1.val)
  have u : Mixed F := (mixed_track _ _).mul ((mixed_block _ _).pow _)
  have v : WeightedNear D e a.1 a.2 := tested_iff.mp t w.2.2
  have ht : price a.1 a.2 (D^2) ≤ e^2 := by
    rw [price_sq _ _ hd]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) v _
  have hw : (w.1.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ w.1.isLt
  have hb : 0 ≤ bill B D n := by
    have h₁ := cost_pos B.shears D
    have h₂ := cost_pos B.powers D
    unfold bill
    positivity
  have hq : pot D (F D) ≤ ((k:ℝ)+1)*bill B D n := by
    rw [add_mul,one_mul]
    exact (pot_track _ _ _ _).trans (add_le_add_left
      ((pot_blocks B D n _).trans (mul_le_mul_of_nonneg_right hw hb)) _)
  exact (u.price_le hd a.1 a.2).trans (by linarith only [ht,hq])

theorem charge_cost (t : Tested B D e) (hd : IsSelfAdjoint D) (n k : ℕ) :
    charge B n k (D^2) ≤ (Fintype.card (Place n k):ℝ) *
      (2*e^2 + 8*((k+1:ℝ)*bill B D n)) := by
  rw [charge_eq]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun w (_ : w ∈ (Finset.univ : Finset (Place n k))) =>
      point_cost t hd w

#print axioms pot_track
#print axioms charge_cost
end
end MIPStar.Connes.Accel
