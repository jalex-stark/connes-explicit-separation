module

public import Connes.HeatChannels
public import Connes.ResidueGap

@[expose] public section
/-! HEAT §5. Paired channels at 50 extra bits for both high-precision tuples. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Weighted
open Accel (Global uniform_shear)
open Thermal (Paired)
variable {d r : ℕ} [NeZero d] {δ : ℝ}

theorem six_paired {B : Six d} (g : B.Strong δ) (up : r ≤ 77) (hd : δ ≤ tiny (r+50)) :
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
  exact both ctrl

#print axioms six_paired
end MIPStar.Connes.Heat
