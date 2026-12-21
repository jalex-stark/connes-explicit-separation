import Deprecated.Connes.Phase3Obstruction.LumenShade

/-! Keep SolarInvoice unchanged. The additional terminal tests are
charged at the potential of a single rotation after the last block. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen.Invoice
open Atlas (Prices Fine rateTip boundTip)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open North (extra extraRate)
open Ledger (Shear Motion load)
open Fare (Tuned tuned)
open Model (pathPos potTrack potBlocks probeBudget)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y β : ℝ} {p : Prices}


open Paid (reserve audit auditEq)

def totalRate (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :=
  Solar.Invoice.totalRate n k ε s x y p β + 1/16*rateTip ε β (load n k ε x y)

theorem bill (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p)
    (b : Basic B D β) (hd : IsSelfAdjoint D) (n k : ℕ) :
    reserve B n k (D^2) ≤ totalRate n k ε s x y p β := by
  have m := mul_le_mul_of_nonneg_left (w.pathBound n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := pathPos B D n
  have ht : disp B.r D ≤ 7*ε := u.moveG 5
  have t : North.Twin D (rotateMap B.r ((Weighted.block B n ^ k) (D^2))) (load n k ε x y) := by
    rw [←Module.End.mul_apply]
    apply North.twin ((mixed_rotate B.r).mul ((mixed_block B n).pow k)) hd
    rw [Module.End.mul_apply]
    unfold load
    linarith only [pot_rotate B.r D ((Weighted.block B n ^ k) D),potBlocks B D n k,m,p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,
      pow_le_pow_left₀ (disp_pos _ _) ht 2,sq_nonneg (7*ε)]
  rw [reserve,LinearMap.add_apply,auditEq,totalRate]
  apply add_le_add (Solar.Invoice.bill u v w f b hd n k)
  linarith only [boundTip u b t.old.plain]

#print axioms bill
end
end MIPStar.Connes.Phase3Obstruction.Lumen.Invoice

namespace MIPStar.Connes.Phase3Obstruction.Lumen.Invoice
open Atlas (Prices Fine)
open Paid (State reserve reservePos)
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
      (totalRate 15000 k ε s x y p β) / (j*tiny r)^2 < 1) :
    ∃ P, State B 15000 P P r k (32*e) q l ∧ 0 < hsNorm P ∧
      disp B.z P ≤ budget 23 (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ j, disp (U j) D ≤ 7*(ε) := by
    rintro (_ | j)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG j
  obtain ⟨hx,hq,he,hu'⟩ := hs
  have hb := div_le_div_of_nonneg_right (bill h v w f b hd 15000 k) (sq_nonneg (j*tiny r))
  obtain ⟨X,hp,hpos,hv,hv'⟩ := jointPick (show Matrix.IsHermitian D from hd) ha U hu
    (reserve B 15000 k) (fun X => reservePos B _ _ (X:=X)) hx hq
    (by norm_num only [Fintype.card_option,Fintype.card_fin,Nat.cast_ofNat]; exact
      (add_le_add_right hb _).trans_lt hu')
  let a := budget r (hsNorm X)
  have p : 0 ≤ a := budget_nonneg r hpos.le
  refine ⟨X,⟨hp,⟨a/32,⟨by positivity,?_⟩,?_⟩,?_⟩,hpos,
    (hv none).trans (mul_le_mul_of_nonneg_right he hpos.le)⟩
  · have m : 1024*((j:ℝ)^2+k) ≤ 1023*(q:ℝ)^2 := by exact_mod_cast c
    rw [mul_assoc] at hv'
    change reserve B 15000 k X ≤ (j*a)^2 at hv'
    change (q*(a/32))^2 + reserve B 15000 k X + k*a^2 ≤ (q*a)^2
    linarith only [hv',mul_le_mul_of_nonneg_right m (sq_nonneg a)]
  · apply (cost_sup _ _ (fun j => hv (some j))).trans_eq
    unfold a Weighted.budget
    push_cast
    ring
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

#print axioms start
end MIPStar.Connes.Phase3Obstruction.Lumen.Invoice
