import scratch.connes.HeatTightChannels
import scratch.connes.ResidueGap

/-! HEAT §7. Uniform inputs for the stronger terminal estimate. -/
namespace MIPStar.Connes.Heat
open AltPort Crown Weighted
open Accel (Global uniform_shear)
variable {d r : ℕ} [NeZero d] {δ : ℝ}

theorem base_tight {B : Base d} (g : B.Inputs δ) (up : r ≤ 77) (hd : δ ≤ tiny (r+50)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.pos
  have a : 2^19*δ ≤ tiny (r+31) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+31)) := by
    apply Global.of_weak (Residue.base_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := uniform_shear g.shear_rows p a
  have ctrl : Control (initial B) δ (r+31) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact Bound.both ctrl

theorem six_tight {B : Six d} (g : B.Strong δ) (up : r ≤ 77) (hd : δ ≤ tiny (r+50)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^19*δ ≤ tiny (r+31) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+31)) := by
    apply Global.of_weak (Residue.six_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := uniform_shear (SixGap.roots g) p a
  have ctrl : Control B δ (r+31) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact Bound.both ctrl

#print axioms base_tight
#print axioms six_tight
end MIPStar.Connes.Heat
