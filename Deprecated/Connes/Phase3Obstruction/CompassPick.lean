import Deprecated.Connes.Phase3Obstruction.CompassBill

/-! The first displacement and the reserve are allocated as in LedgerPick. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Atlas (Prices Fine)
open Brisk (State reserve reservePos)
open Ledger (Shear Motion)
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 820000
set_option maxRecDepth 12000
variable {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d}
variable {r k e q l j : ℕ}

variable {ε s x y β : ℝ} {p : Prices}
theorem start (h : Accel.Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β) (hd : IsSelfAdjoint D)
    (ha : hsNorm D = 1) (c : 1024*(j^2+k) ≤ 1023*q^2)
    (hs : 0 < 2*e*tiny r ∧ 0 < j*tiny r ∧ 2*e*tiny r ≤ tiny 23 ∧
      (10:ℝ)*(2*(7*(ε))) / (2*e*tiny r)^2 +
      (totalRate 50000 k ε s x y p β) / (j*tiny r)^2 < 1) :
    ∃ P, State B 50000 P P r k (32*e) q l ∧ 0 < hsNorm P ∧
      disp B.z P ≤ budget 23 (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ j, disp (U j) D ≤ 7*(ε) := by
    rintro (_ | j)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG j
  obtain ⟨hx,hq,he,hu'⟩ := hs
  have hb := div_le_div_of_nonneg_right (bill h v w f b hd 50000 k) (sq_nonneg (j*tiny r))
  obtain ⟨X,hp,hpos,hv,hv'⟩ := jointPick (show Matrix.IsHermitian D from hd) ha U hu
    (reserve B 50000 k) (fun X => reservePos B _ _ (X:=X)) hx hq
    (by norm_num only [Fintype.card_option,Fintype.card_fin,Nat.cast_ofNat]; exact
      (add_le_add_right hb _).trans_lt hu')
  let a := budget r (hsNorm X)
  have p : 0 ≤ a := budget_nonneg r hpos.le
  refine ⟨X,⟨hp,⟨a/32,⟨by positivity,?_⟩,?_⟩,?_⟩,hpos,
    (hv none).trans (mul_le_mul_of_nonneg_right he hpos.le)⟩
  · have m : 1024*((j:ℝ)^2+k) ≤ 1023*(q:ℝ)^2 := by exact_mod_cast c
    rw [mul_assoc] at hv'
    change reserve B 50000 k X ≤ (j*a)^2 at hv'
    change (q*(a/32))^2 + reserve B 50000 k X + k*a^2 ≤ (q*a)^2
    linarith only [hv',mul_le_mul_of_nonneg_right m (sq_nonneg a)]
  · apply (cost_sup _ _ (fun j => hv (some j))).trans_eq
    unfold a Weighted.budget
    push_cast
    ring
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

#print axioms start
end MIPStar.Connes.Phase3Obstruction.Compass
