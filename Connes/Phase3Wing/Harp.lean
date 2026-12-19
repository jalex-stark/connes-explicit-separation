import Connes.Phase3Wing.Halves
import Connes.Phase3Wing.FiberReturn
import Connes.Phase3Wing.LaceBound
import Connes.Phase3Wing.HarpPerfect
import Connes.Phase3Wing.HarpReader
import Connes.Phase3Wing.HarpResolve

/-! The signed board removes a binary question without adding ternary
questions. The missing comparisons use only the first thirteen extensions. -/
namespace MIPStar.Connes.Phase3Wing.Harp
open Matrix AltPort Square Trit Clip Cross Crown
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

structure Result (g : CGame) (x y n w p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = y
  nA : g.nA = 3
  nB : g.nB = 2
  weights : g.weights.length = n
  unit_weights : ∀ v ∈ g.weights, v.2.2 = 1
  wins : g.wins.length = w
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny p
  strict : g.qValue < 1

theorem close {l y m n b : ℕ} {s : Scheme l y}
    (sz : (Clip.game s).weights.length = n ∧ (Clip.game s).wins.length = m)
    (co : (Clip.game s).coValue = 1) (p : (Clip.game s).qValue ≤ 1 - tiny b) :
    Result (Clip.game s) l y n m b := by
  refine ⟨?_,rfl,rfl,rfl,rfl,sz.1,Lace.unit_weights _,sz.2,co,p,p.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans co)

private theorem apart : Twine.Tally.separate scheme = true := by decide
private theorem live_pairs : (Clip.rules scheme).all Rule.relevant = true := by decide
private theorem won : ((Clip.rules scheme).map Twine.Tally.counts).sum = 950 := by decide

theorem exact_size : game.weights.length = 262 ∧ game.wins.length = 950 := by
  have h := Twine.Tally.tally apart live_pairs
  exact ⟨h.1.trans count,h.2.trans won⟩

theorem unit_weights : ∀ v ∈ game.weights, v.2.2 = 1 := Lace.unit_weights scheme

variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 98 → Square.Obs d}

theorem recoverPoint (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (ht : size T = 1) (q : 4291000000000*δ ≤ tiny r) : Phase3Gap.Point.Witness (tiny r) := by
  obtain ⟨m,⟨v⟩⟩ := Harp.data ev n
  let g : Registers T Q (84000*δ) := ⟨by positivity,v.mat,v.proj,
    fun i => (v.copy i).mono (by linarith only [n])⟩
  have u := Cross.of_raw g (Clip.read_raw (ev.mono (by linarith only [n])))
  obtain ⟨t,b⟩ := Vein.play (Clip.read_raw ev) u (finish ev n g m v) early Harp.permits
    Harp.enough Harp.direct
  obtain ⟨u,v,Z,hz,⟨z⟩⟩ := Fiber.simulation b ht Harp.usable
  exact Harp.sharp (Halves.attempt z) hz (by linarith only [q,n])

theorem point_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result game 98 60 262 950 (2*r+92) :=
  Harp.close (s:=scheme) exact_size commuting (Lace.sound (C:=4291000000000)
    (by norm_num) (by rw [count]; norm_num) recoverPoint h)

#print axioms exact_size
#print axioms unit_weights
#print axioms recoverPoint
#print axioms point_of
end MIPStar.Connes.Phase3Wing.Harp
