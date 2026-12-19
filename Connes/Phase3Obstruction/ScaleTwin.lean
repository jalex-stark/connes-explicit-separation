import Connes.Phase3Obstruction.ScaleHeat

/-!
The lamp channel has five extra bits of precision. Keep them
when applying the two regularity profiles on the common pad.
-/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound capAt heatSquared)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem earlyFive (hr : r ≤ 64) (g : Control B δ (r+13)) (u₁ : Bound B.powers (tiny (r+13+1))) (hn : n = 2^12) : Paired B.H (tiny (r+5)) := by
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
    have a := Steep.capAt u₁ X hx 2048 (hn.trans (by decide))
    rw [Nat.cast_ofNat] at a
    have e : length B.powers n X ≤ 15*Real.sqrt (cost B.powers X) + 512*tiny (r+13+1) := by
      have ht := (tiny_pos (r+13+1)).le
      apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
      linarith only [a,Real.sq_sqrt (cost_pos B.powers X),cost_pos B.powers X,
        sq_nonneg (tiny (r+13+1)),mul_nonneg (Real.sqrt_nonneg (cost B.powers X)) ht]
    have u := (dist _ _ _).trans e
    exact u.trans (add_le_add
      (by linarith only [p,Real.sqrt_nonneg (cost B.H X)]) (by rw [show (512:ℝ) = 2^9 by norm_num]; exact tiny_mul (by omega)))
  · intro X hx
    rw [← cost_egy]
    have m := Steep.heatSquared hn.ge u₁ (by omega) hx
    have t : Real.sqrt (cost B.powers (heat B.powers n X)) ≤ 15*tiny (r+13+1) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by linarith only [m,sq_nonneg (tiny (r+13+1))]⟩
    have l := g.a.after t
    rw [total_eq] at l
    have b : Real.sqrt (cost B.H (heat B.powers n X)) ≤ 32*tiny (r+13+1) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
        linarith only [l,sq_nonneg (tiny (r+13+1))]⟩
    apply b.trans
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)

theorem twinBoth (g : Control B δ (r+13)) (v₁ : Shift B.shears (tiny (r+13)))
    (u₁ : Bound B.powers (tiny (r+13+1))) (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (r+13+1)) (hr : r ≤ 64) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) :=
  ⟨earlyFive hr g u₁ rfl,paired g v₁ u₁ p hd₁ rfl hr,five g rfl⟩

open Accel (Global)

variable {h : ℕ} {U : Fin h → UnitaryMatrix d} {q : ℝ}

omit [NeZero d] in
theorem coarse (h : Bound U q) : Global U q := by
  intro X hx
  rw [Accel.Gap]
  linarith only [h X hx,cost_pos U X]

omit [NeZero d] in
theorem strong (h : FiniteMatrixWeakGap U (1/100) ((4096*δ)^2)) (p : 0 ≤ δ)
    (a : 2^12*δ ≤ q) : Shift U q ∧ Global U q := by
  have t : (4096*δ)^2 ≤ q^2 := pow_le_pow_left₀ (by positivity) (by linarith only [a]) _
  refine ⟨?_,Global.of_weak h (by norm_num) t⟩
  intro X hx
  rw [cost_egy]
  linarith only [h X hx,t]

theorem twinBase {B : Base d} (g : B.Inputs δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+25)) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.pos
  have a : 2^12*δ ≤ tiny (r+13) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+13+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+13+1)) := (Bend.baseBound g).raise (by positivity) y
  have u : Global B.powers (tiny (r+13)) :=
    coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := strong (first g) p a
  have ctrl : Control (initial B) δ (r+13) := by
    refine ⟨base_series g,base_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact g.averaged hx ht hu hv
  exact twinBoth ctrl v₁ u₁ (baseBridges g) (by linarith only [y]) up

theorem twinSix {B : Six d} (g : B.Strong δ) (up : r ≤ 64) (hd : δ ≤ tiny (r+25)) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.oa.pos
  have a : 2^12*δ ≤ tiny (r+13) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+13+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+13+1)) := (Bend.sixBound g).raise (by positivity) y
  have u : Global B.powers (tiny (r+13)) :=
    coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := strong (other g) p a
  have ctrl : Control B δ (r+13) := by
    refine ⟨six_series g,six_moves g,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g hx ht hu hv
  exact twinBoth ctrl v₁ u₁ (sixBridges g) (by linarith only [y]) up

#print axioms twinBase
#print axioms twinSix
end MIPStar.Connes.Phase3Obstruction.Scale
