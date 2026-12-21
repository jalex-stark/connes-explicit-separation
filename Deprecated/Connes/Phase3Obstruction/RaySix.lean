import Deprecated.Connes.Phase3Obstruction.RayHeat

/-! Feed the unequal tolerances through the paired channels of CometTwin
and CometWarm. The spectral estimates apply on the original space and
the common extension, as required in MercurySix. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open AltPort Crown Weighted ConnesSeven Heat ATCutPad ATCutPad.Independent
variable {d : ℕ} {B : Six d} {δ : ℝ}
set_option maxHeartbeats 1200000
open Accel (Global)
open Steep (Bound)
open Mercury (Prepared)
open Terminal
set_option exponentiation.threshold 2048
variable [NeZero d] {r : ℕ}

open Mercury (movement)
variable {s n : ℕ} {β : ℝ}

theorem prepare (g : Control B (9/2*δ) s) (v₁ : Scale.Shift B.shears (tiny s))
    (u₁ : Bound B.powers (tiny (s+1))) (gv : Regular B δ) (hd₁ : 2048*δ ≤ tiny (s+1))
    (hr : 69 ≤ s) (hu : s+1 ≤ 76) (hn : n = 2^14) (ready : Thermal.Ready B.G β) :
    Prepared B.G β := by
  intro X hx e he h
  have hp := (tiny_pos s).le
  have he' : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (tiny_pos _).le) he
  have z : 2^34*tiny s ≤ e := by
    linarith only [he,tiny_anti hr,show 2^34*tiny 69 = 128*tiny 42 by norm_num [tiny]]
  have a := gain g v₁ u₁ gv hd₁ hu hn X hx 65 (by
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

theorem twinSix {B : Six d} (g : Regular B δ) (up : r ≤ 63) (hd : δ ≤ tiny (r+24)) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.oa.pos
  have a : 2^12*δ ≤ tiny (r+12) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+12+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+12+1)) := g.lamp.raise (by positivity) y
  have u : Global B.powers (tiny (r+12)) :=
    Scale.coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := Scale.strong g.shear p a
  have ctrl : Control B (9/2*δ) (r+12) := by
    refine ⟨six_series g.strong,six_moves g.strong,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g.strong hx ht hu hv
  exact twinBoth ctrl v₁ u₁ g (by linarith only [y]) up

theorem warmSix {B : Six d} (g : Regular B δ) (lo : 57 ≤ r) (up : r ≤ 63) (hd : δ ≤ tiny (r+24)) :
    Thermal.Ready B.G (tiny r) → Prepared B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^12*δ ≤ tiny (r+12) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 2^11*δ ≤ tiny (r+12+1) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have u₁ : Bound B.powers (tiny (r+12+1)) := g.lamp.raise (by positivity) y
  have u : Global B.powers (tiny (r+12)) :=
    Scale.coarse (u₁.raise (tiny_pos _).le (tiny_anti (by omega)))
  obtain ⟨v₁,v⟩ := Scale.strong g.shear p a
  have ctrl : Control B (9/2*δ) (r+12) := by
    refine ⟨six_series g.strong,six_moves g.strong,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g.strong hx ht hu hv
  exact prepare ctrl v₁ u₁ g (by linarith only [y]) (by omega) (by omega) rfl

theorem impossible (h : B.Inputs (9/2*tiny 81) (tiny 15)) (v : Regular B (tiny 81)) : False := by
  obtain ⟨q,s,_⟩ := twinSix (r:=57) v (by decide) le_rfl
  have g := v.pad
  obtain ⟨_,k,j⟩ := twinSix (r:=57) g (by decide) le_rfl
  have w := warmSix (r:=57) g (by decide) (by decide) le_rfl k.ready
  exact Mercury.impossible Mass62.provide Mass57.provide mercurySixFit h q s j.ready k.ready w
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass57.test,Mass57.tuned]) le_rfl

#print axioms impossible
end MIPStar.Connes.Phase3Obstruction.Ray
