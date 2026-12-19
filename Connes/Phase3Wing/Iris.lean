import Connes.Phase3Wing.IrisPerfect
import Connes.Phase3Wing.IrisResolve
import Connes.Phase3Wing.IrisSize
import Connes.Phase3Wing.HarpReader
import Connes.Phase3Wing.VeinAssemble
import Connes.Phase3Wing.FiberReturn
import Connes.Phase3Wing.Halves
import Connes.Phase3Wing.Block

/-! A 49 by 60 question game with four and two answers.
Both signs of the common activation fit in each four-way answer. -/
namespace MIPStar.Connes.Phase3Wing.Iris
open Matrix AltPort Square Crown Prism
set_option maxHeartbeats 3400000
set_option maxRecDepth 65536
variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 98 → Square.Obs d}

theorem recoverPoint (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (ht : size T = 1) (q : 4291000000000*δ ≤ tiny r) : Phase3Gap.Point.Witness (tiny r) := by
  obtain ⟨g,u⟩ := Vein.registers good Iris.first Iris.second all_done n ev
  have e := Iris.finish ev n g
  obtain ⟨t,b⟩ := Vein.play (Clip.read_raw ev) u e early permits Iris.enough direct
  obtain ⟨u,v,Z,hz,⟨z⟩⟩ := Fiber.simulation b ht Harp.usable
  exact Harp.sharp (Halves.attempt z) hz (by linarith only [q,n])

theorem obstruction (h : ¬ Phase3Gap.Point.Witness (tiny r)) : Refutes scheme (r+42) := by
  intro d k T X Q ht ev
  have n := (tiny_pos (r+42)).le
  apply h (recoverPoint ev n ht ?_)
  have q : 2^42*tiny (r+42) ≤ tiny r := tiny_mul (by omega)
  linarith only [q,n]

structure Result (g : CGame) (b : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = 49
  nY : g.nY = 60
  nA : g.nA = 4
  nB : g.nB = 2
  weights : g.weights.length = 184
  unit : ∀ v ∈ g.weights, v.2.2 = 1
  wins : g.wins.length = 948
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny b
  strict : g.qValue < 1

theorem point_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result smaller (2*r+92) := by
  have q := small_bound (s:=scheme) (j:=8) (obstruction h) (by rw [rect_mass]; decide)
  rw [show (r+42)*2+8 = 2*r+92 by omega] at q
  refine ⟨?_,rfl,rfl,rfl,rfl,exact_size.1,unit_weights,exact_size.2,commuting,q,
    q.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans commuting)

#print axioms recoverPoint
#print axioms obstruction
#print axioms point_of
end MIPStar.Connes.Phase3Wing.Iris
