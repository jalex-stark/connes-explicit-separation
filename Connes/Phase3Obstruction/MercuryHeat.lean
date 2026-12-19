import Connes.Phase3Obstruction.ScaleTwin

/-!
One preliminary cycle suffices to reduce the input cost in WordPush.
The first movement allowance is 48 times root energy. The later
256-coefficient smoother acts on an input of much smaller energy.
Only inputs from the regular algebra need this strengthened estimate.
-/
namespace MIPStar.Connes.Phase3Obstruction.Mercury
open AltPort Crown Weighted Heat Finset
open Variance (Bridges)
open Steep (Bound)
open Scale (Shift)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ β e : ℝ}

def Prepared (G : Fin 9 → UnitaryMatrix d) (β : ℝ) :=
  ∀ (X : CMatrix d), matrixOpNorm X ≤ 1 → ∀ e : ℝ, 128*tiny 42 ≤ e →
    Real.sqrt (cost G X) ≤ e → ∃ Y, matrixOpNorm Y ≤ 1 ∧
      hsNorm (X-Y) ≤ 50*e + β ∧ ∀ i, disp (G i) Y ≤ 6*β

theorem movement (g : Control B δ s) (v₁ : Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - B.channel n X)^2 ≤ 2304 * cost B.G X + 2500000 * tiny s ^ 2 := by
  have u := compactSeries g.a X hx
  rw [total_eq] at u
  have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
    (g.a.order 0).pos) g.hd 2
  have hs : 24*cost B.shears X ≤ 15*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) :=
    Fare.shears ⟨1,B.r,B.t,1⟩ X
  have a := distanceHeat B.powers n X (rotateMap B.r (heat B.shears n X))
  have b := distanceRotate B.r X (heat B.shears n X)
  have c := distanceHeat B.shears n X X
  rw [sub_self,hsNorm_zero] at c
  rw [Six.channel_eq,Six.half]
  have l := u₁.raise (tiny_pos _).le (show tiny (s+1) ≤ tiny s from tiny_anti (by omega))
  linarith only [a,b,c,Steep.shortSquared hn l X hx,Scale.shortSquared hn v₁ X hx,
    SixGap.split_cost B X,hs,u,hd,cost_pos B.H X,cost_pos B.shears X,sq_nonneg (disp B.r X),
    cost_pos B.G X,sq_nonneg (tiny s)]

theorem prepare (g : Control B δ s) (v₁ : Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (s+1))
    (hr : 70 ≤ s) (hu : s+1 ≤ 108) (hn : n = 2^14) (ready : Thermal.Ready B.G β) :
    Prepared B.G β := by
  intro X hx e he h
  have hp := (tiny_pos s).le
  have he' : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (tiny_pos _).le) he
  have z : 2^35*tiny s ≤ e := by
    linarith only [he,tiny_anti hr,show 2^35*tiny 70 = 128*tiny 42 by norm_num [tiny]]
  have a := Scale.gain g v₁ u₁ p hd₁ hu hn X hx 65 (by
    rw [Nat.cast_ofNat];exact Scale.reach g v₁ u₁ hn X hx)
  rw [Nat.cast_ofNat] at a
  have b : hsNorm (X - B.channel n X) ≤ 49*e := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [movement g v₁ u₁ hn X hx,(Real.sqrt_le_iff.mp h).2,
      pow_le_pow_left₀ (by positivity) z 2,sq_nonneg (tiny s)]
  have c : Real.sqrt (cost B.G (B.channel n X)) ≤ e/256 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [a,mul_le_mul h z (by positivity) he',
      pow_le_pow_left₀ (by positivity) z 2,sq_nonneg e]
  have hy : matrixOpNorm (B.channel n X) ≤ 1 := heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  obtain ⟨Y,hY,h₁,h₂⟩ := WordPush.smooth ready hy
    (show (0:ℝ) ≤ 6 by norm_num) (by norm_num)
  exact ⟨Y,hY,(triangle X (B.channel n X) Y).trans (by linarith only [b,c,h₁]),h₂⟩

#print axioms prepare
end MIPStar.Connes.Phase3Obstruction.Mercury
