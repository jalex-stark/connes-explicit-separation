import Deprecated.Connes.CarryCut
import Deprecated.Connes.Phase3Obstruction.SixSteps
import Deprecated.Connes.SkewHeat
import Deprecated.Connes.Phase3Obstruction.FourSmoothing

/-! Use SkewHeat's 13-bit weak gaps with the six-step estimate. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat
open Accel (Global)
variable {d r : ℕ} [NeZero d] {δ : ℝ}

theorem base34 {B : Base d} (g : B.Inputs δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+34)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.pos
  have a : 2^13*δ ≤ tiny (r+21) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+21)) := by
    apply Global.of_weak (Skew.base_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := Skew.first g a
  have ctrl : Control (initial B) δ (r+21) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact pairedBoth ctrl up

theorem six34 {B : Six d} (g : B.Strong δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+34)) :
    Paired B.H (tiny r) ∧ Paired B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^13*δ ≤ tiny (r+21) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+21)) := by
    apply Global.of_weak (Skew.six_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have v := Skew.other g a
  have ctrl : Control B δ (r+21) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact pairedBoth ctrl up

theorem denial94 : Heat.Denial 94 := by
  intro d hd B h
  exact ATCutMassFit.smoothSix (δ:=tiny 94) (β:=tiny 60) (η:=tiny 15) (by
    intro n hn A a
    exact six34 a (by decide) le_rfl) (by norm_num [tiny]) le_rfl le_rfl h

theorem rigid98 : Rigidity (tiny 98) := by
  refine ATCutMassFit.smoothFour (δ:=tiny 98) (β:=tiny 64) ?_ (by norm_num [tiny]) le_rfl
    (tiny_anti (by decide))
  intro n hn A a
  exact base34 a (by decide) le_rfl

#print axioms denial94
#print axioms rigid98
end MIPStar.Connes.Phase3Obstruction
