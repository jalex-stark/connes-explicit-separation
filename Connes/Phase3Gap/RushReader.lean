import Connes.Phase3Gap.RushSteps
import Connes.Phase3Gap.PanelChord
import Connes.Phase3Gap.PanelWalk
import Connes.Phase3Gap.RushFlags
import Connes.Phase3Gap.Minor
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
import Connes.Phase3Weft.Recover

/-! Assemble the priced Braid reader. The cyclic proof and the
three-block seed use the larger scale. The chord substitutions and
the matching generators use the smaller scale. -/
namespace MIPStar.Connes.Phase3Gap.RushReader
open Square Crown Crest Braid Tradeoff Weft
noncomputable section
variable {d k r l t : ℕ} {ε η : ℝ} {T Z : Rect d k}
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem lift_core {X : Fin 24 → U d} (u : Cyclic.TestCore Z ε X) (h : ε ≤ η) :
    Cyclic.TestCore Z η X := by
  have inc {x y : U d} (b : Bound Z ε 48 x y) : Bound Z η 48 x y :=
    AtVec.mono b (mul_le_mul_of_nonneg_left h (by positivity))
  exact ⟨inc u.lamp_a,inc u.lamp_r,inc u.rot,inc u.ord⟩

theorem convert {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (RushBraid.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (g : RushBraid.Inputs (Bound Z η) X (-1))
    (u : Cyclic.TestCore (Cyclic.State Z) (31500*η) (Cyclic.Lift (restore X)))
    (z : 31/64 ≤ size Z) (q : 1350000*η ≤ tiny r) : Witness (tiny r) := by
  let θ := ((2625:ℕ):ℝ)*η
  let γ := 31500*η
  obtain ⟨b,c⟩ := RushFlags.bounds m p g
  have ep := Panels.trip (by positivity) (Panels.pair (by positivity) b)
  rw [show Bound (Cyclic.State Z) (((12000:ℕ):ℝ)*η) 126 = Bound (Cyclic.State Z) γ 48 by
    unfold Bound γ
    push_cast
    rw [show (126:ℝ)*(12000*η) = 48*(31500*η) by ring]] at ep
  have cp := Panels.allChords (by positivity) (Panels.bothChords (by positivity) c)
  rw [show Bound (Cyclic.State Z) (((1000:ℕ):ℝ)*η) 126 = Bound (Cyclic.State Z) θ 48 by
    unfold Bound θ
    push_cast
    rw [show (126:ℝ)*(1000*η) = 48*(2625*η) by ring]] at cp
  have f (i : Fin 24) : Step θ (Cyclic.State Z) (Cyclic.State Z)
      (Cyclic.Lift (restore X) i) (Cyclic.Lift (restore Y) i) := RushSteps.cycled m p i
  have t' := fun i => Crest.moves (f i)
  have w : 0 ≤ θ := by unfold θ; positivity
  have v : 0 ≤ γ := by unfold γ; positivity
  have le : 596*θ ≤ 50*γ := by unfold θ γ; push_cast; linarith only [p]
  apply Six.normalize (u:=Crest.expand (Cyclic.Lift (restore X)))
    (v:=Crest.expand (Cyclic.Lift (restore Y)))
    (η:=((50:ℕ):ℝ)*γ) (Six.lower z)
  · intro i
    exact (Crest.mirrors t' w i).mono (by push_cast; linarith only [w,le])
  · exact PanelWalk.walk t' ep v u cp w le
  · push_cast
    unfold γ
    linarith only [q]

theorem sharp (s : Attempt Frame.table T ε) (ht : size T = 1)
    (q : 1350000*ε ≤ tiny r) : Witness (tiny r) := by
  have z := s.frame.origin_large ht (by linarith only [q,s.pos,tiny_one r])
  have m := RushBraid.mirror_all s
  have g := RushBraid.small s
  have p : 0 ≤ 204 * ε := by linarith only [s.pos]
  have step (i : Fin 20) :
      Moves s.Z (204*ε) 1 (RushBraid.letters s i) (RushBraid.partners s i) := by
    simpa [Moves] using (m i).weaken ((show ∀ j, RushBraid.fee j ≤ 204 by decide) i) s.pos
  have h : Cyclic.Basic (Bound s.Z (204*ε) 16) (RushBraid.letters s) := by
    rw [← show (((204:ℕ):ℝ)*ε) = 204*ε by norm_num,← Fare.rescale]
    exact ⟨g.c3.weaken (by decide) s.pos,g.c7.weaken (by decide) s.pos,
      g.c8.weaken (by decide) s.pos,g.c9.weaken (by decide) s.pos,g.c10.weaken (by decide) s.pos⟩
  have u := Minor.both step h p
  apply convert m s.pos g _ z q
  apply lift_core (Cyclic.triple (by positivity) (Cyclic.double (by positivity) u.1 u.2))
  linarith only [s.pos]

theorem first (s : Attempt Frame.table T ε) (ht : size T = 1)
    (q : 2^21*ε ≤ tiny r) : Witness (tiny r) :=
  sharp s ht (by linarith only [q,s.pos])

theorem braidRows {s : Layout 51 l t} (g : s.Valid Frame.table) :
    Forces (s.board Frame.table) 7 :=
  Phase3Weft.forces (a:=21) g (by decide) first

#print axioms sharp
#print axioms braidRows
end
end MIPStar.Connes.Phase3Gap.RushReader
