import Deprecated.Connes.Phase3Obstruction.MercuryHeat

/-! Construct the preliminary uniform cycle on the padded base
or the padded six-tuple, following ScaleTwin. -/
namespace MIPStar.Connes.Phase3Obstruction.Mercury
open AltPort Crown Weighted Heat Finset
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound)
open Scale (Shift)
open Accel (Global)
set_option maxHeartbeats 1000000

variable {d r : ℕ} [NeZero d] {δ : ℝ}

theorem warmBase {B : Base d} (g : B.Inputs δ) (lo : 57 ≤ r) (up : r ≤ 64) (hd : δ ≤ tiny (r+25)) :
    Thermal.Ready B.G (tiny r) → Prepared B.G (tiny r) := by
  have p := g.pos
  have a : 2^12*δ ≤ tiny (r+13) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+13+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+13+1)) := (Bend.baseBound g).raise (by positivity) y
  have u : Global B.powers (tiny (r+13)) :=
    Scale.coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := Scale.strong (Scale.first g) p a
  have ctrl : Control (initial B) δ (r+13) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact prepare ctrl v₁ u₁ (baseBridges g) (by linarith only [y]) (by omega) (by omega) rfl

theorem warmSix {B : Six d} (g : B.Strong δ) (lo : 57 ≤ r) (up : r ≤ 64) (hd : δ ≤ tiny (r+25)) :
    Thermal.Ready B.G (tiny r) → Prepared B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^12*δ ≤ tiny (r+13) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+13+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+13+1)) := (Bend.sixBound g).raise (by positivity) y
  have u : Global B.powers (tiny (r+13)) :=
    Scale.coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := Scale.strong (Scale.other g) p a
  have ctrl : Control B δ (r+13) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact prepare ctrl v₁ u₁ (sixBridges g) (by linarith only [y]) (by omega) (by omega) rfl

#print axioms warmSix
#print axioms warmBase
end MIPStar.Connes.Phase3Obstruction.Mercury
