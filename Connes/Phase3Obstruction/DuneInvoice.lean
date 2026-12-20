import Connes.Phase3Obstruction.DuneTerminal

/-! Adapt BriskInvoice and NorthInvoice to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Dune.Invoice
open Atlas (Prices Fine rateTip boundTip)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Paid (firstEq lastEq)
open North (Twin twin)
open Ledger (Shear Motion load)
open Model (pathPos potTrack potBlocks probeBudget)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y β : ℝ} {p : Prices}

def baseCost (B : Base d) (n : ℕ) (X : CMatrix d) : ℝ :=
  (∑ i : Fin 3, Slots.factor (.inl i) * Slots.slotPrice B n (.inl i) X) +
    4/25 * (∑ i : Fin 4, Slots.slotPrice B n (.inr (.inl i)) X) +
    Slots.slotPrice B n (.inr (.inr 1)) X

omit [NeZero d] in
theorem sumEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    Paid.first B n X + Paid.last B n X = baseCost B n X + 2/9 * Credit.localChecks B n X := by
  rw [firstEq,lastEq,baseCost]
  ring

omit [NeZero d] in
theorem plainInvoice (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y)
    (f : Fine B D p) (b : Basic B D β)
    (h : ∀ j : Track n, Twin D (track B j X) L)
    (g : ∀ j t, Twin D (probeAt B n 0 j t X) L) :
    baseCost B n X ≤
      (n+1:ℝ)*(1/324*Fare.shearRate s L + (1/16+25/9)*Dawn.Invoice.lampRate p s x y L) +
        ((n/2:ℕ):ℝ)*(16/25*Dawn.Invoice.lampRate p s x y L) + rateTip ε β L := by
  have l (j : Fin 3) : Slots.slotPrice B n (.inl j) X ≤
      (n+1:ℝ)*(if j = 0 then Fare.shearRate s L else Dawn.Invoice.lampRate p s x y L) := by
    rw [Slots.slotLane]
    apply le_trans (b:=∑ _t : Fin (n+1), if j = 0 then Fare.shearRate s L else Dawn.Invoice.lampRate p s x y L)
    · apply sum_le_sum
      intro t _
      rw [Slots.lanePrice]
      split
      · exact Ledger.shearBound v (h (j,t)).old
      · exact Dawn.Invoice.boundLamp v w f (h (j,t)).old (h (j,t)).panel
    · simp
  have m : (∑ j : Fin 4, Slots.slotPrice B n (.inr (.inl j)) X) ≤
      4*(((n/2:ℕ):ℝ)*Dawn.Invoice.lampRate p s x y L) := by
    apply le_trans (b:=∑ _j : Fin 4, ∑ _t : Fin (n/2), Dawn.Invoice.lampRate p s x y L)
    · apply sum_le_sum
      intro j _
      rw [Slots.slotMove]
      exact sum_le_sum fun t _ =>
        Dawn.Invoice.boundLamp v w f (g j (Slots.halfTime n t)).old (g j (Slots.halfTime n t)).panel
    · simp
  have t (j : Fin 2) : Slots.slotPrice B n (.inr (.inr j)) X ≤ rateTip ε β L := by
    rw [Slots.slotTip]
    exact boundTip u b (h (0,tipTime n j)).old.plain
  unfold baseCost
  have l₀ := l 0
  have l₁ := l 1
  have l₂ := l 2
  norm_num only [if_true,if_pos rfl,if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0)] at l₀ l₁ l₂
  have s₃ (f : Fin 3 → ℝ) : ∑ j, f j = f 0 + (f 1 + f 2) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [s₃]
  norm_num only [Slots.factor,if_true,if_pos rfl,if_neg (by decide : (1:Fin 3) ≠ 0),
    if_neg (by decide : (2:Fin 3) ≠ 0),if_neg (by decide : (2:Fin 3) ≠ 1),
    if_neg (by decide : (1:Fin 2) ≠ 0)]
  linarith only [l₀,l₁,l₂,m,t 1]

def baseRate (n : ℕ) (ε s x y : ℝ) (p : Prices) (β L : ℝ) :=
  (n+1:ℝ)*(1/324*Fare.shearRate s L + (1/16+25/9)*Dawn.Invoice.lampRate p s x y L) +
    ((n/2:ℕ):ℝ)*(16/25*Dawn.Invoice.lampRate p s x y L) + rateTip ε β L

theorem netRate (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β)
    (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    baseCost B n ((Weighted.block B n ^ i) (D^2)) ≤ baseRate n ε s x y p β (load n k ε x y) := by
  have m := mul_le_mul_of_nonneg_left (w.pathBound n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := pathPos B D n
  apply plainInvoice u v w f b
  · intro j
    have a := (mixed_track B j).mul ((mixed_block B n).pow i)
    apply twin a hd
    rw [Module.End.mul_apply]
    unfold load
    linarith only [potTrack B D ((Weighted.block B n ^ i) D) j,potBlocks B D n i,m,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg (7*ε)]
  · intro j t
    have ht : disp (out B j) D ≤ 7*ε := by rw [out,disp_inv]; exact u.moveG _
    rw [probeAt,pow_zero,Module.End.mul_apply,Module.End.mul_apply,Module.End.one_apply]
    apply twin (mixed_probe B n i j t) hd
    unfold load
    linarith only [probeBudget hi B D j t,m,pow_le_pow_left₀ (disp_pos _ _) ht 2]

#print axioms netRate
end
end MIPStar.Connes.Phase3Obstruction.Dune.Invoice
