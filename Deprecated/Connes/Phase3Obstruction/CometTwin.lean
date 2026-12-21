import Deprecated.Connes.Phase3Obstruction.CometHeat

/-!
The lamp channel has five extra bits of precision. Keep them
when applying the two regularity profiles on the common pad.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound capAt heatSquared)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem twinBoth (g : Control B δ (r+12)) (v₁ : Scale.Shift B.shears (tiny (r+12)))
    (u₁ : Bound B.powers (tiny (r+12+1))) (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (r+12+1)) (hr : r ≤ 63) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) :=
  ⟨earlyFive hr g u₁ rfl,paired g v₁ u₁ p hd₁ rfl hr,five g rfl⟩

open Accel (Global)

theorem twinBase {B : Base d} (g : B.Inputs δ) (up : r ≤ 63) (hd : δ ≤ tiny (r+24)) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.pos
  have a : 2^12*δ ≤ tiny (r+12) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+12+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+12+1)) := (Bend.baseBound g).raise (by positivity) y
  have u : Global B.powers (tiny (r+12)) :=
    Scale.coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := Scale.strong (Scale.first g) p a
  have ctrl : Control (initial B) δ (r+12) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact twinBoth ctrl v₁ u₁ (baseBridges g) (by linarith only [y]) up

theorem twinSix {B : Six d} (g : B.Strong δ) (up : r ≤ 63) (hd : δ ≤ tiny (r+24)) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.oa.pos
  have a : 2^12*δ ≤ tiny (r+12) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+12+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+12+1)) := (Bend.sixBound g).raise (by positivity) y
  have u : Global B.powers (tiny (r+12)) :=
    Scale.coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := Scale.strong (Scale.other g) p a
  have ctrl : Control B δ (r+12) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact twinBoth ctrl v₁ u₁ (sixBridges g) (by linarith only [y]) up

#print axioms twinBase
#print axioms twinSix
end MIPStar.Connes.Phase3Obstruction.Comet
