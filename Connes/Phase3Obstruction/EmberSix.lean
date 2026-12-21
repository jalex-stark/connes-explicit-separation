import Connes.Phase3Obstruction.EmberHeat

/-! Feed the unequal tolerances through the paired channels of CometTwin
and CometWarm. The spectral estimates apply on the original space and
the common extension, as required in MercurySix. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open AltPort Crown Weighted ConnesSeven Heat ATCutPad ATCutPad.Independent
variable {d : ℕ} {B : Six d} {δ : ℝ}
set_option maxHeartbeats 1200000
open Accel (Global)
open Steep (Bound)
open Mercury (Prepared)
open Terminal
set_option exponentiation.threshold 2048
variable [NeZero d] {r : ℕ}

open Ray (Regular)
open Flint (Shift)
variable {s n : ℕ} {β : ℝ}

theorem twinSix {B : Six d} (g : Regular B δ) (up : r ≤ 63) (hd : δ ≤ tiny (r+22)) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.oa.pos
  have a : 2^11*δ ≤ tiny (r+11) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 640*δ ≤ (5/16*tiny (r+11)) := by linarith only [a]
  have u₁ : Bound B.powers ((5/16*tiny (r+11))) := (lamp g).raise (by positivity) y
  have u : Global B.powers (tiny (r+11)) :=
    Scale.coarse (u₁.raise (by have := (tiny_pos (r+11)).le; positivity) (by linarith only [(tiny_pos (r+11)).le]))
  have v : Global B.shears (tiny (r+11)) := Global.of_weak (shear g) (by norm_num)
    (pow_le_pow_left₀ (by positivity) (by linarith only [a,p]) 2)
  have v₁ : Shift B.shears (3/5*tiny (r+11)) := by
    intro X hx
    rw [cost_egy]
    have w : 1200*δ ≤ 3/5*tiny (r+11) := by linarith only [a,p]
    linarith only [shear g X hx,pow_le_pow_left₀ (by positivity) w 2,matrixCoordinateEnergy_nonneg B.shears X]
  have ctrl : Control B (9/2*δ) (r+11) := by
    refine ⟨six_series g.strong,six_moves g.strong,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g.strong hx ht hu hv
  exact twinBoth ctrl v₁ u₁ g (by linarith only [y]) up

end MIPStar.Connes.Phase3Obstruction.Ember
