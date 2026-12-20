import Connes.Phase3Obstruction.EmberHeat

/-! Feed the unequal tolerances through the paired channels of CometTwin
and CometWarm. The spectral estimates apply on the original space and
the common extension, as required in MercurySix. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open AltPort Crown Weighted ConnesSeven Heat ATCutPad ATCutPad.Independent
variable {d : ℕ} {B : Six d} {δ : ℝ}
set_option maxHeartbeats 1200000
open Accel (Global)
open Steep (Bound)
open Mercury (Prepared)
open Terminal
set_option exponentiation.threshold 2048
variable [NeZero d] {r : ℕ}

open Ray (Regular)
open Flint (Shift)
variable {s n : ℕ} {β : ℝ}

theorem prepare (g : Control B (9/2*δ) s) (v₁ : Shift B.shears (3/5*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (gv : Regular B δ) (hd₁ : 640*δ ≤ (5/16*tiny s))
    (hr : 68 ≤ s) (hu : s+2 ≤ 76) (hn : n = 5600) (ready : Thermal.Ready B.G β) :
    Prepared B.G β := by
  intro X hx e he h
  have hp := (tiny_pos s).le
  have he' : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (tiny_pos _).le) he
  have z : 2^33*tiny s ≤ e := by
    linarith only [he,tiny_anti hr,show 2^33*tiny 68 = 128*tiny 42 by norm_num [tiny]]
  have a := gain g v₁ u₁ gv hd₁ hu hn X hx 70 (by
    rw [Nat.cast_ofNat];exact reach g v₁ u₁ hn X hx)
  rw [Nat.cast_ofNat] at a
  have b : hsNorm (X - B.channel n X) ≤ 99/2*e := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [movement g v₁ u₁ hn X hx,(Real.sqrt_le_iff.mp h).2,
      pow_le_pow_left₀ (by positivity) z 2,sq_nonneg (tiny s)]
  have c : Real.sqrt (cost B.G (B.channel n X)) ≤ e/512 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [a,mul_le_mul h z (by positivity) he',
      pow_le_pow_left₀ (by positivity) z 2,sq_nonneg e]
  have hy : matrixOpNorm (B.channel n X) ≤ 1 := heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  obtain ⟨Y,hY,h₁,h₂⟩ := WordPush.smooth ready hy
    (show (0:ℝ) ≤ 6 by norm_num) (by norm_num)
  exact ⟨Y,hY,(triangle X (B.channel n X) Y).trans (by linarith only [b,c,h₁]),h₂⟩

theorem twinSix {B : Six d} (g : Regular B δ) (up : r ≤ 63) (hd : δ ≤ tiny (r+22)) :
    Paired B.H (tiny (r+5)) ∧ Paired B.G (tiny r) ∧ Paired B.H (tiny r) := by
  have p := g.oa.pos
  have a : 2^11*δ ≤ tiny (r+11) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 640*δ ≤ (5/16*tiny (r+11)) := by linarith only [a]
  have u₁ : Bound B.powers ((5/16*tiny (r+11))) := (lamp g).raise (by positivity) y
  have u : Global B.powers (tiny (r+11)) :=
    Scale.coarse (u₁.raise (by have := (tiny_pos (r+11)).le; positivity) (by linarith only [(tiny_pos (r+11)).le]))
  have v : Global B.shears (tiny (r+11)) := Global.of_weak (shear g) (by norm_num)
    (pow_le_pow_left₀ (by positivity) (by linarith only [a,p]) 2)
  have v₁ : Shift B.shears (3/5*tiny (r+11)) := by
    intro X hx
    rw [cost_egy]
    have w : 1200*δ ≤ 3/5*tiny (r+11) := by linarith only [a,p]
    linarith only [shear g X hx,pow_le_pow_left₀ (by positivity) w 2,matrixCoordinateEnergy_nonneg B.shears X]
  have ctrl : Control B (9/2*δ) (r+11) := by
    refine ⟨six_series g.strong,six_moves g.strong,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g.strong hx ht hu hv
  exact twinBoth ctrl v₁ u₁ g (by linarith only [y]) up

theorem warmSix {B : Six d} (g : Regular B δ) (lo : 57 ≤ r) (up : r ≤ 63) (hd : δ ≤ tiny (r+22)) :
    Thermal.Ready B.G (tiny r) → Prepared B.G (tiny r) := by
  have p := g.oa.pos
  have a : 2^11*δ ≤ tiny (r+11) :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 640*δ ≤ (5/16*tiny (r+11)) := by linarith only [a]
  have u₁ : Bound B.powers ((5/16*tiny (r+11))) := (lamp g).raise (by positivity) y
  have u : Global B.powers (tiny (r+11)) :=
    Scale.coarse (u₁.raise (by have := (tiny_pos (r+11)).le; positivity) (by linarith only [(tiny_pos (r+11)).le]))
  have v : Global B.shears (tiny (r+11)) := Global.of_weak (shear g) (by norm_num)
    (pow_le_pow_left₀ (by positivity) (by linarith only [a,p]) 2)
  have v₁ : Shift B.shears (3/5*tiny (r+11)) := by
    intro X hx
    rw [cost_egy]
    have w : 1200*δ ≤ 3/5*tiny (r+11) := by linarith only [a,p]
    linarith only [shear g X hx,pow_le_pow_left₀ (by positivity) w 2,matrixCoordinateEnergy_nonneg B.shears X]
  have ctrl : Control B (9/2*δ) (r+11) := by
    refine ⟨six_series g.strong,six_moves g.strong,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g.strong hx ht hu hv
  exact prepare ctrl v₁ u₁ g (by linarith only [y]) (by omega) (by omega) rfl

theorem impossible (h : B.Inputs (9/2*tiny 79) (tiny 15)) (v : Regular B (tiny 79)) : False := by
  obtain ⟨q,s,_⟩ := twinSix (r:=57) v (by decide) le_rfl
  have g := v.pad
  obtain ⟨_,k,j⟩ := twinSix (r:=57) g (by decide) le_rfl
  have w := warmSix (r:=57) g (by decide) (by decide) le_rfl k.ready
  exact Mercury.impossible Mass62.provide Mass57.provide mercurySixFit h q s j.ready k.ready w
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass57.test,Mass57.tuned]) le_rfl

#print axioms impossible
end MIPStar.Connes.Phase3Obstruction.Ember
