module

public import Connes.SkewLamps
public import Connes.SkewShears

@[expose] public section
/-! SKEW §6. Uniform paired channels at a cost of 44 bits. -/
namespace MIPStar.Connes.Skew
open ThomGame.Analysis Crown Weighted Heat
open Accel (Global)
variable {d r : ℕ} [NeZero d] {δ : ℝ}

theorem base_pair {B : Base d} (g : B.Inputs δ) (up : r ≤ 77) (hd : δ ≤ tiny (r+44)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.pos
  have a : 2^13*δ ≤ tiny (r+31) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+31)) := by
    apply Global.of_weak (Skew.base_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := first g a
  have ctrl : Control (initial B) δ (r+31) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact Bound.both ctrl

theorem six_pair {B : Six d} (g : B.Strong δ) (up : r ≤ 77) (hd : δ ≤ tiny (r+44)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^13*δ ≤ tiny (r+31) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+31)) := by
    apply Global.of_weak (Skew.six_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := other g a
  have ctrl : Control B δ (r+31) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact Bound.both ctrl

#print axioms base_pair
#print axioms six_pair
end MIPStar.Connes.Skew
