import Connes.Phase3Obstruction.LedgerSigns
import Connes.Phase3Obstruction.LedgerMotion

/-! Apply FareInvoice with independent motion and shear scales.
The nonflat, flat and tip estimates retain the original hypothesis. -/
namespace MIPStar.Connes.Phase3Obstruction.Ledger
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Brisk (baseCost rateTip boundTip)
open Fare (Tuned tuned)
open Model (pathPos potTrack potBlocks probeBudget)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y : ℝ}

open RootSOS RootSOS.Witness in
omit [NeZero d] in
theorem shearBound (u : Shear B D ε) (h : Tuned D X L) : shearPrice B X ≤ Fare.shearRate ε L := by
  change 1/2*toll B.shears X ≤ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [toll_eq]
  have m (p : Site) :
      coef p * probe (endpoints B.shears p) X ≤
        (5*ε^2) * (coef p * Fare.site p ^ 2) + coef p * (5*L) := by
    apply (mul_le_mul_of_nonneg_left (h.middle (endpointsTight u p)) (coef_pos p)).trans_eq
    change coef p * (5*(Fare.site p*ε)^2+5*L) = _
    ring
  apply (sum_le_sum (s:=univ) fun p _ => m p).trans
  rw [sum_add_distrib,←mul_sum,←sum_mul,coef_sum]
  linarith only [mul_le_mul_of_nonneg_left Fare.mean (sq_nonneg ε)]

omit [NeZero d] in
theorem plainInvoice (u : Raw B D ε) (v : Shear B D s)
    (h : ∀ j : Track n, Tuned D (track B j X) L)
    (g : ∀ j t, Tuned D (probeAt B n 0 j t X) L) :
    baseCost B n X ≤
      (n+1:ℝ)*(1/576*Fare.shearRate s L + (1/64+1)*Fare.rateLamp ε L) +
        ((n/2:ℕ):ℝ)*(16/25*Fare.rateLamp ε L) + rateTip ε L := by
  have l (j : Fin 3) : Aggregate.slotPrice B n (.inl j) X ≤
      (n+1:ℝ)*(if j = 0 then Fare.shearRate s L else Fare.rateLamp ε L) := by
    rw [Aggregate.slotLane]
    apply le_trans (b:=∑ _t : Fin (n+1), if j = 0 then Fare.shearRate s L else Fare.rateLamp ε L)
    · apply sum_le_sum
      intro t _
      rw [Aggregate.lanePrice]
      split
      · exact shearBound v (h (j,t))
      · exact Fare.boundLamp u (h (j,t))
    · simp
  have m : (∑ j : Fin 4, Aggregate.slotPrice B n (.inr (.inl j)) X) ≤
      4*(((n/2:ℕ):ℝ)*Fare.rateLamp ε L) := by
    apply le_trans (b:=∑ _j : Fin 4, ∑ _t : Fin (n/2), Fare.rateLamp ε L)
    · apply sum_le_sum
      intro j _
      rw [Aggregate.slotMove]
      exact sum_le_sum fun t _ => Fare.boundLamp u (g j (Aggregate.halfTime n t))
    · simp
  have t (j : Fin 2) : Aggregate.slotPrice B n (.inr (.inr j)) X ≤ rateTip ε L := by
    rw [Aggregate.slotTip]
    exact boundTip u (h (0,tipTime n j)).plain
  unfold baseCost
  have l₀ := l 0
  have l₁ := l 1
  have l₂ := l 2
  norm_num only [if_true,if_pos rfl,if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0)] at l₀ l₁ l₂
  have s₃ (f : Fin 3 → ℝ) : ∑ j, f j = f 0 + (f 1 + f 2) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [s₃]
  norm_num only [Aggregate.factor,if_true,if_pos rfl,if_neg (by decide : (1:Fin 3) ≠ 0),
    if_neg (by decide : (2:Fin 3) ≠ 0),if_neg (by decide : (2:Fin 3) ≠ 1),
    if_neg (by decide : (1:Fin 2) ≠ 0)]
  linarith only [l₀,l₁,l₂,m,t 1]

def load (n k : ℕ) (ε x y : ℝ) := (101/100*k+1:ℝ) * path n x y + 202*(7*ε)^2

def baseRate (n : ℕ) (ε s L : ℝ) :=
  (n+1:ℝ)*(1/576*Fare.shearRate s L + (1/64+1)*Fare.rateLamp ε L) +
    ((n/2:ℕ):ℝ)*(16/25*Fare.rateLamp ε L) + rateTip ε L

theorem netRate (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y)
    (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    baseCost B n ((Weighted.block B n ^ i) (D^2)) ≤ baseRate n ε s (load n k ε x y) := by
  have m := mul_le_mul_of_nonneg_left (w.pathBound n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := pathPos B D n
  apply plainInvoice u v
  · intro j
    have a := (mixed_track B j).mul ((mixed_block B n).pow i)
    apply tuned a hd
    rw [Module.End.mul_apply]
    unfold load
    linarith only [potTrack B D ((Weighted.block B n ^ i) D) j,potBlocks B D n i,m,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg (7*ε)]
  · intro j t
    have ht : disp (out B j) D ≤ 7*ε := by rw [out,disp_inv]; exact u.moveG _
    rw [probeAt,pow_zero,Module.End.mul_apply,Module.End.mul_apply,Module.End.one_apply]
    apply tuned (mixed_probe B n i j t) hd
    unfold load
    linarith only [probeBudget hi B D j t,m,pow_le_pow_left₀ (disp_pos _ _) ht 2]

#print axioms netRate
end
end MIPStar.Connes.Phase3Obstruction.Ledger
