import Deprecated.Connes.Phase3Obstruction.Stage

/-!
Initial and terminal conditions for the integer scheduling argument.
The final conversion uses Weighted.project as in Carry.finish.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Hinge Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {d n : ℕ} [NeZero d] {B : Base d} {D P Q : CMatrix d}
variable {r k e q l : ℕ}

theorem beginStage
    (h : Accel.Raw B D (2*tiny r)) (hd : IsSelfAdjoint D) (ha : hsNorm D = 1)
    (hs : 0 < 2*e*tiny r ∧ 0 < q*tiny r ∧ 2*e*tiny r ≤ tiny 23 ∧
      (10:ℝ)*(2*(7*(2*tiny r))) / (2*e*tiny r)^2 +
      fee (2^18) k * (tiny r)^2 / (q*tiny r)^2 < 1) :
    ∃ P, Stage B (2^18) P P r k e q l ∧ 0 < hsNorm P ∧
      disp B.z P ≤ budget 23 (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ j, disp (U j) D ≤ 7*(2*tiny r) := by
    rintro (_ | j)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG j
  obtain ⟨hx,hq,he,hu'⟩ := hs
  have hb := div_le_div_of_nonneg_right (totalFee h hd (2^18) k) (sq_nonneg (q*tiny r))
  obtain ⟨X,hp,hpos,hv,hv'⟩ := jointPick (show IsHermitian D from hd) ha U hu
    (Hinge.total B (2^18) k) (fun X => Hinge.positive _ _ _ X) hx hq
      (by norm_num only [Fintype.card_option,Fintype.card_fin,Nat.cast_ofNat]; exact
        (add_le_add_right hb _).trans_lt hu')
  refine ⟨X,⟨hp,?_,Account.of_total hp.nonneg ?_,?_⟩,hpos,
    (hv none).trans (mul_le_mul_of_nonneg_right he hpos.le)⟩
  · apply (cost_sup _ _ (fun j => hv (some j))).trans_eq
    unfold Weighted.budget
    ring
  · rwa [Weighted.budget,← mul_assoc]
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

theorem endStage (h : Stage B n P Q r 0 e q l) (hp : 0 < hsNorm P)
    (hz : disp B.z P ≤ budget 23 (hsNorm P))
    (hh : 24 ≤ l ∧ 6*e*tiny r ≤ 15/16*tiny 110 ∧ 8*q*tiny r ≤ tiny 111) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny 104) (tiny 15) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  obtain ⟨hl,he,hq⟩ := hh
  have hs : 15/16*hsNorm P ≤ hsNorm Q := by
    have t := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at t
    have y := h.near.trans (budget_le (n:=4) ha (by omega))
    rw [Weighted.budget, show tiny 4 = 1/16 by norm_num [tiny]] at y
    linarith only [t,y]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  apply Weighted.project (n:=104) (m:=15) (B:=B) h.proj (by linarith only [hp,hd]) (by decide)
  · intro i
    apply (disp_le_sqrt B.G Q i (k:=6) (by norm_num) (by norm_num)).trans
    apply (mul_le_mul_of_nonneg_left h.energy (by norm_num : (0:ℝ) ≤ 6)).trans
    apply le_trans _ (budget_mono 110 hs)
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right he ha]
  · apply (move_lipschitz B.z P Q).trans
    have hx := (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=23) (m:=1) ha (by norm_num) hl)
    exact ((add_le_add hz hx).trans (budget_sum (k:=22) ha (by decide) (by decide))).trans
      (change_scale hb hd (by decide))
  · intro i
    have t := h.mass.paid.at_start (mul_nonneg (by positivity) (budget_nonneg _ ha))
      h.proj.nonneg (sub_nonneg.mp h.proj.one_sub_nonneg)
    apply WeightedNear.mono (t (.inr (.inr i)))
    apply le_trans _ (change_scale (j:=111) hb hd (by decide))
    unfold Weighted.budget
    linarith only [mul_le_mul_of_nonneg_right hq ha]

#print axioms beginStage
#print axioms endStage
end MIPStar.Connes.Phase3Obstruction
