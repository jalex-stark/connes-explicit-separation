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

/-! The sharper common normalization applies unchanged to any valid row move.
For the unmoved Fold65 program we use the focused reading, with the sum of
the sixteen squared error bounds controlling any restricted bit. -/
namespace MIPStar.Connes.Phase3Gap.Six
open Square Crown Weft Tradeoff Finset
noncomputable section
variable {n m t l d k r : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

def plain (n : ℕ) : Layout n n 0 := ⟨id,fun i => Fin.elim0 i,Sum.inl⟩

def source (u : Weft.Trial ((plain n).board c) T ε) : Square.Trial c T ε :=
  ⟨u.P,u.Q,u.pos,fun x y hy a b bad => by
    have h : y ∈ ((plain n).board c).choices x := by
      simpa [Layout.board,Layout.choices,plain] using hy
    exact u.test x y h a b (((plain n).compare c x y hy a b).trans bad)⟩

theorem total (s : Square.Trial c T ε) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) :
    Energy.Budget T (s.P x) (s.Q y) (c.check x y) (ε/8) := by
  unfold Energy.Budget
  apply le_trans (b:=∑ _i : I, ∑ _j : I, (ε/32)^2)
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split
    · exact sq_nonneg _
    · rename_i he
      have e := s.test _ _ h i j (Bool.eq_false_iff.mpr he)
      exact pow_le_pow_left₀ (AltPort.rectHSNorm_nonneg _ _) (by linarith only [e]) 2
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

def attempt (s : Square.Trial c T ε) : Attempt c T (ε/4) where
  P := s.P
  Q := s.Q
  pos := div_nonneg s.pos (by norm_num)
  test x y h a b mask _ hp := by
    rw [show ε/4/2 = ε/8 by ring]
    exact Square.restricted (total s x y h) (div_nonneg s.pos (by norm_num)) a b mask hp

end
end MIPStar.Connes.Phase3Gap.Six
