import Deprecated.Connes.Phase3Wing.Flags
import Deprecated.Connes.Phase3Wing.Backwards
import Deprecated.Connes.Phase3Wing.Cycled
import Connes.Phase3Gap.PanelChord
import Connes.Phase3Gap.PanelWalk
import Deprecated.Connes.Phase3Gap.NewForce

/-! The focused Twine reader with the measured cost of each comparison.
The common price in the cyclic and seed estimates is 1,417,500 units.
The generator mirrors and chord identities use 105,000 units. -/
namespace MIPStar.Connes.Phase3Wing.Priced
open Square Crown Crest Twine Phase3Gap
noncomputable section
variable {d k r : ℕ} {ε η : ℝ} {T Z : Rect d k}
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem lift_core {X : Fin 24 → U d} (u : Cyclic.TestCore Z ε X) (h : ε ≤ η) :
    Cyclic.TestCore Z η X := by
  have inc {x y : U d} (b : Bound Z ε 48 x y) : Bound Z η 48 x y :=
    AtVec.mono b (mul_le_mul_of_nonneg_left h (by positivity))
  exact ⟨inc u.lamp_a,inc u.lamp_r,inc u.rot,inc u.ord⟩

theorem convert {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Moves Z η (FareTwine.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (g : FareTwine.Inputs (Bound Z η) X (-1))
    (z : 31/64 ≤ size Z) (q : 60750000*η ≤ tiny r) : Witness (tiny r) := by
  let θ := ((105000:ℕ):ℝ)*η
  let γ := 1417500*η
  have u : Cyclic.TestCore (Cyclic.State Z) γ (Cyclic.Lift (restore X)) := by
    have w (i : Fin 20) := (narrow m p i).mono (show 2004*η ≤ 4096*η by linarith only [p])
    exact lift_core (Backwards.lift w p g) (by unfold γ; linarith only [p])
  obtain ⟨b,c⟩ := Flags.bounds m p g
  have ep := Panels.trip (by positivity) (Profile.pair (by positivity) b)
  rw [show Bound (Cyclic.State Z) (((540000:ℕ):ℝ)*η) 126 = Bound (Cyclic.State Z) γ 48 by
    unfold Bound γ
    push_cast
    rw [show (126:ℝ)*(540000*η) = 48*(1417500*η) by ring]] at ep
  have cp := Panels.allChords (by positivity) (Panels.bothChords (by positivity) c)
  rw [show Bound (Cyclic.State Z) (((40000:ℕ):ℝ)*η) 126 = Bound (Cyclic.State Z) θ 48 by
    unfold Bound θ
    push_cast
    rw [show (126:ℝ)*(40000*η) = 48*(105000*η) by ring]] at cp
  have f (i : Fin 24) : Step θ (Cyclic.State Z) (Cyclic.State Z)
      (Cyclic.Lift (restore X) i) (Cyclic.Lift (restore Y) i) := cycled m p i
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
    (q : 60750000*ε ≤ tiny r) : Witness (tiny r) := by
  have z := s.frame.origin_large ht (by linarith only [q,s.pos,tiny_one r])
  exact convert (FareTwine.mirror_all s) s.pos (FareTwine.small s) z q

theorem reader : Reading Frame.table 24 := by
  intro d k r T ε s ht he
  apply sharp (Six.attempt s) ht
  have e : 2^24*ε ≤ tiny r :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))
  linarith only [s.pos,e]

#print axioms sharp
#print axioms reader
end
end MIPStar.Connes.Phase3Wing.Priced
