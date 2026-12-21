import Deprecated.Connes.Phase3Obstruction.CometTwin

/-!
One preliminary cycle suffices to reduce the input cost in WordPush.
The first movement allowance is 48 times root energy. The later
256-coefficient smoother acts on an input of much smaller energy.
Only inputs from the regular algebra need this strengthened estimate.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Weighted Heat Finset
open Variance (Bridges baseBridges sixBridges)
open Accel (Global)
open Steep (Bound)
open Scale (Shift)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ β e : ℝ}

open Mercury (Prepared movement)

theorem prepare (g : Control B δ s) (v₁ : Scale.Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (s+1))
    (hr : 69 ≤ s) (hu : s+1 ≤ 108) (hn : n = 2^14) (ready : Thermal.Ready B.G β) :
    Prepared B.G β := by
  intro X hx e he h
  have hp := (tiny_pos s).le
  have he' : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (tiny_pos _).le) he
  have z : 2^34*tiny s ≤ e := by
    linarith only [he,tiny_anti hr,show 2^34*tiny 69 = 128*tiny 42 by norm_num [tiny]]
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

theorem warmBase {B : Base d} (g : B.Inputs δ) (lo : 57 ≤ r) (up : r ≤ 63) (hd : δ ≤ tiny (r+24)) :
    Thermal.Ready B.G (tiny r) → Prepared B.G (tiny r) := by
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
  exact prepare ctrl v₁ u₁ (baseBridges g) (by linarith only [y]) (by omega) (by omega) rfl

theorem warmSix {B : Six d} (g : B.Strong δ) (lo : 57 ≤ r) (up : r ≤ 63) (hd : δ ≤ tiny (r+24)) :
    Thermal.Ready B.G (tiny r) → Prepared B.G (tiny r) := by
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
  exact prepare ctrl v₁ u₁ (sixBridges g) (by linarith only [y]) (by omega) (by omega) rfl

#print axioms warmSix
#print axioms warmBase
end MIPStar.Connes.Phase3Obstruction.Comet
