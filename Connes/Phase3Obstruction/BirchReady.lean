import Connes.Phase3Obstruction.BirchChannel

/-! The two inputs to the algebra constructions use the original
lamp tuple and the enlarged full tuple. The extension uses the
usual nine-coordinate estimates only. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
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
open Ember (gain reach lamp)
variable {s n : ℕ} {β : ℝ}

theorem prepare (g : Control B (9/2*δ) s) (v₁ : Flint.Shift B.shears (3/5*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (gv : Regular B δ) (hd₁ : 640*δ ≤ (5/16*tiny s))
    (hr : 67 ≤ s) (hu : s+2 ≤ 76) (hn : n = 5600) (ready : Thermal.Ready B.G β) :
    Prepared B.G β := by
  intro X hx e he h
  have hp := (tiny_pos s).le
  have he' : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (tiny_pos _).le) he
  have z : 2^32*tiny s ≤ e := by
    linarith only [he,tiny_anti hr,show 2^32*tiny 67 = 128*tiny 42 by norm_num [tiny]]
  have a := gain g v₁ u₁ gv hd₁ hu hn X hx 70 (by
    rw [Nat.cast_ofNat];exact reach g v₁ u₁ hn X hx)
  rw [Nat.cast_ofNat] at a
  have b : hsNorm (X - B.channel n X) ≤ 99/2*e := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [Ember.movement g v₁ u₁ hn X hx,(Real.sqrt_le_iff.mp h).2,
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

theorem ready (g : Regular B δ) (hd : δ ≤ tiny 78) :
    Paired B.H (tiny 65) ∧ Paired (append B.G) (tiny 57) ∧
    (Thermal.Ready B.G (tiny 56) → Prepared B.G (tiny 56)) := by
  have p := g.oa.pos
  have a : 2^11*δ ≤ tiny 67 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 640*δ ≤ (5/16*tiny 67) := by linarith only [a]
  have u₁ : Bound B.powers ((5/16*tiny 67)) := (lamp g).raise (by positivity) y
  have u : Global B.powers (tiny 67) :=
    Scale.coarse (u₁.raise (mul_nonneg (by norm_num) (tiny_pos 67).le) (by linarith only [(tiny_pos 67).le]))
  have v : Global B.shears (tiny 67) := Global.of_weak (Ember.shear g) (by norm_num)
    (pow_le_pow_left₀ (by positivity) (by linarith only [a,p]) 2)
  have v₁ : Flint.Shift B.shears (3/5*tiny 67) := by
    intro X hx
    rw [cost_egy]
    have w : 1200*δ ≤ 3/5*tiny 67 := by linarith only [a,p]
    linarith only [Ember.shear g X hx,pow_le_pow_left₀ (by positivity) w 2,matrixCoordinateEnergy_nonneg B.shears X]
  have ctrl : Control B (9/2*δ) 67 := by
    refine ⟨six_series g.strong,six_moves g.strong,by linarith only [p,a],by omega,u,v,?_⟩
    intro X w hx ht hu hv
    exact SixGap.averaged g.strong hx ht hu hv
  have d : 2048*δ ≤ tiny 67 := by linarith only [a]
  exact ⟨earlyFive (r:=56) (by decide) g d u₁ rfl,paired ctrl v₁ u₁ g d,
    prepare ctrl v₁ u₁ g y (by decide) (by decide) rfl⟩

#print axioms ready
end MIPStar.Connes.Phase3Obstruction.Birch
