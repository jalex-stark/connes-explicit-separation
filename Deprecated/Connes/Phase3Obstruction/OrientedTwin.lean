import Deprecated.Connes.Phase3Obstruction.OrientedHeat

/-!
The lamp channel has six extra bits of precision. Keep them
when applying the two regularity profiles on the common pad.
-/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem earlyFive (hr : r ≤ 64) (g : Control B δ (r+16)) (u₁ : Accel.Global B.powers (tiny (r+16+2))) (hn : n = 2^14) : Paired B.H (tiny (r+6)) := by
  have hc := SixGap.powers_le B
  refine ⟨matrixMarkovPowerCP B.powers n,matrixLazyMarkov_pow_one _ _,
    matrixLazyMarkov_pow_trace _ _,⟨(tiny_pos _).le,?_,?_⟩,Heat.Bound.first_pair (by omega) hc⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    have a := hc X
    rw [cost_sum] at a
    norm_num at a
    have p : Real.sqrt (cost B.powers X) ≤ 12*Real.sqrt (cost B.H X) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by
        linarith only [a,cost_pos B.H X,Real.sq_sqrt (cost_pos B.H X)]⟩
    have u := (dist _ _ _).trans (Heat.short hn u₁ (tiny_pos _).le X hx)
    exact u.trans (add_le_add
      (by linarith only [p,Real.sqrt_nonneg (cost B.H X)]) (by rw [show (2048:ℝ) = 2^11 by norm_num]; exact tiny_mul (by omega)))
  · intro X hx
    rw [← cost_egy]
    have l := g.a.after (root hn u₁ (by omega) hx)
    rw [total_eq] at l
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+16+2) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+16+2))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem twinBoth (g : Control B δ (r+16))
    (u₁ : Accel.Global B.powers (tiny (r+16+2))) (hd₁ : 256*δ ≤ tiny (r+16+2)) (hr : r ≤ 64) :
    Paired B.H (tiny (r+6)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) :=
  ⟨earlyFive hr g u₁ rfl,paired g u₁ hd₁ rfl hr,five g rfl⟩

open Accel (Global)

theorem twinBase {B : Base d} (g : B.Inputs δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+29)) :
    Paired B.H (tiny (r+6)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.pos
  have a : 2^13*δ ≤ tiny (r+16) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+16)) := by
    apply Global.of_weak (Skew.base_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have y : 2^11*δ ≤ tiny (r+16+2) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Global B.powers (tiny (r+16+2)) := by
    apply Global.of_weak (baseMeanWeak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) y 2,sq_nonneg δ]
  have v := Skew.first g a
  have ctrl : Control (initial B) δ (r+16) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact twinBoth ctrl u₁ (by linarith only [y,p]) up

theorem twinSix {B : Six d} (g : B.Strong δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+29)) :
    Paired B.H (tiny (r+6)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.oa.pos
  have a : 2^13*δ ≤ tiny (r+16) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u : Global B.powers (tiny (r+16)) := by
    apply Global.of_weak (Skew.six_weak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) a 2,sq_nonneg δ]
  have y : 2^11*δ ≤ tiny (r+16+2) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Global B.powers (tiny (r+16+2)) := by
    apply Global.of_weak (sixMeanWeak g) le_rfl
    linarith only [pow_le_pow_left₀ (by positivity) y 2,sq_nonneg δ]
  have v := Skew.other g a
  have ctrl : Control B δ (r+16) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact twinBoth ctrl u₁ (by linarith only [y,p]) up

#print axioms twinBase
#print axioms twinSix
end MIPStar.Connes.Phase3Obstruction.Oriented
