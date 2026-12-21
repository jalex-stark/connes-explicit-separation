import Deprecated.Connes.Phase3Obstruction.SolarInvoice

/-! Adapt NorthBill and NorthPick to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Invoice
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


open Central.Exchange (Combo combo)
open Credit (localChecks checksEq)
open Paid (reserve first last lastPos reserveStep)

def fullRate (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :=
  baseRate n ε s x y p β (load n k ε x y) + 2/9*extra ε β (load n k ε x y)

def totalRate (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :=
  32/3*fullRate n k ε s x y p β

theorem reserveAt (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β) (hd : IsSelfAdjoint D) (n : ℕ)
    {m : ℕ} (hi : i+m ≤ k) :
    reserve B n m ((Weighted.block B n ^ i) (D^2)) +
      levelFee m * last B n ((Weighted.block B n ^ i) (D^2)) ≤
      (∑ j ∈ range (m+1), levelFee j) * (fullRate n k ε s x y p β) := by
  have h {i : ℕ} (hi : i ≤ k) (m : ℕ) :
      levelFee m * (Paid.first B n ((Weighted.block B n ^ i) (D^2)) +
        last B n ((Weighted.block B n ^ i) (D^2))) ≤ levelFee m * (fullRate n k ε s x y p β) := by
    rw [sumEq,fullRate]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [netRate u v w f b hd hi n,extraRate u w b hd hi n]) (levelBase _).1
  induction m generalizing i with
  | zero =>
    rw [reserve,sum_range_one,show levelFee 0 = 1 by norm_num [levelFee,level],one_mul,one_mul]
    simpa only [show levelFee 0 = 1 by norm_num [levelFee,level],one_mul] using h (i:=i) (by omega) 0
  | succ m ih =>
    have a := ih (i:=i+1) (by omega)
    rw [pow_succ',Module.End.mul_apply] at a
    rw [reserveStep,sum_range_succ]
    linarith only [a,h (i:=i) (by omega) (m+1)]

theorem bill (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β) (hd : IsSelfAdjoint D) (n k : ℕ) :
    reserve B n k (D^2) ≤ totalRate n k ε s x y p β := by
  have a := reserveAt u v w f b hd n (i:=0) (k:=k) (m:=k) (by omega)
  rw [pow_zero,Module.End.one_apply] at a
  have hp : 0 ≤ D^2 := by simpa only [hd.star_eq, sq] using star_mul_self_nonneg D
  have A := le_trans (le_add_of_nonneg_right (mul_nonneg (levelBase k).1 (lastPos B n hp))) a
  have F : 0 ≤ fullRate n k ε s x y p β := by
    by_contra! H
    have S : 0 < ∑ j ∈ range (k+1), levelFee j := by
      apply Finset.sum_pos _ (nonempty_range_iff.mpr (by omega))
      intro j _
      unfold levelFee
      have t := levelPos j
      positivity
    exact (not_lt_of_ge ((Paid.reservePos B n k hp).trans A)) (mul_neg_of_pos_of_neg S H)
  exact A.trans (mul_le_mul_of_nonneg_right (levelBound (k+1)) F)

#print axioms bill
end
end MIPStar.Connes.Phase3Obstruction.Solar.Invoice

namespace MIPStar.Connes.Phase3Obstruction.Solar.Invoice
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
end MIPStar.Connes.Phase3Obstruction.Solar.Invoice
