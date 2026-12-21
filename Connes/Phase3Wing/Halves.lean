import Connes.Phase3Gap.Six
import Connes.Phase3Gap.TightTurn
import Connes.SaberSeal
import Connes.Weft.Equal
import Connes.FocusWitness
import Connes.Fold65Edges
import Connes.CrownLetters
import Connes.CarryShift
import Connes.Accel.Walk
import Connes.HingeExtract
import Connes.HingeGames
import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget
import Connes.SkewSwing
import Connes.DoubleGames
import Connes.Tradeoff.Shard55
import Connes.Tradeoff.Single10
import Connes.Tradeoff.Single11
import Connes.Tradeoff.Single13x8
import Connes.Tradeoff.Single14x8
import Connes.Tradeoff.Single17x12
import Connes.Tradeoff.SingleWing

/-! A board comparison rejects at most two row answers for each fixed
column answer. Sum those eight amplitudes in squared norm without
counting all sixteen cells. -/
namespace MIPStar.Connes.Phase3Wing.Halves
open Square Win Finset AltPort
noncomputable section
variable {n m d k : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
set_option maxHeartbeats 1450000
set_option maxRecDepth 32768

def failures (V : I → Bool) := ∑ i, if V i then (0:ℕ) else 1

theorem bound (c : Board n m) (x : Fin n) (y : Fin m) (b : I) :
    failures (fun i => c.check x y i b) ≤ 2 := by
  have p : ∀ j : J, ∀ z : Bool, failures (fun i => sign i j == z) ≤ 2 := by decide
  have q : ∀ j : J, ∀ v : K, ∀ u : J,
      failures (fun i => decide (u ≠ 0 ∨ gray i = (ends j v).1 ∨ gray i = (ends j v).2)) ≤ 2 :=
    by decide
  have r : ∀ j : J, ∀ z w : Bool, failures (fun i => decide ((sign i j ^^ z) = w)) ≤ 2 :=
    by decide
  unfold Board.check
  cases h : c.row x with
  | some i =>
    cases e : c.col y with
    | some j => exact p j (colsign b j i)
    | none => exact q (c.color y) (side none b) i
  | none =>
    dsimp only
    cases g : c.slot x (c.color y) (side (c.col y) b) with
    | none => exact (show failures (fun _ => true) ≤ 2 by decide)
    | some a =>
      rcases a with ⟨z,f⟩
      by_cases a : y = z
      · subst z
        simp only [ne_eq,not_true_eq_false,false_or]
        exact r (c.color y) f (sign b 1)
      · dsimp only
        simp only [ne_eq,a,not_false_eq_true,true_or]
        exact (show failures (fun _ => true) ≤ 2 by decide)

theorem budget (s : Trial c T ε) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) :
    Energy.Budget T (s.P x) (s.Q y) (c.check x y) (17*ε/192) := by
  unfold Energy.Budget
  rw [sum_comm]
  apply le_trans (b:=∑ _j : I, 2*(ε/32)^2)
  · apply sum_le_sum
    intro j _
    let f := fun i => c.check x y i j
    apply le_trans (b:=∑ i, ((if f i then 0 else 1 : ℕ):ℝ)*(ε/32)^2)
    · apply sum_le_sum
      intro i _
      dsimp [f]
      split
      · simp
      · rename_i e
        simp only [Nat.cast_one,one_mul]
        have a := s.test _ _ h i j (Bool.eq_false_iff.mpr e)
        exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (by linarith only [a]) 2
    · rw [← Finset.sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound c x y j) (sq_nonneg _)
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    nlinarith only [sq_nonneg ε]

def attempt (s : Trial c T ε) : Attempt c T (17*ε/96) where
  P := s.P
  Q := s.Q
  pos := by have := s.pos; positivity
  test x y h a b mask _ hp := by
    rw [show 17*ε/96/2 = 17*ε/192 by ring]
    exact Square.restricted (budget s x y h) (by have := s.pos; positivity) a b mask hp

#print axioms bound
#print axioms budget
#print axioms attempt
end
end MIPStar.Connes.Phase3Wing.Halves
