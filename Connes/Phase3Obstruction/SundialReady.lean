import Connes.Phase3Obstruction.SundialEarly

/-! As in BirchReady, apply an initial long cycle when the incoming
energy is large. Return both the original and the padded controls. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted Heat
open Birch (append)
open Steep (Bound)
open Mercury (Prepared)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 970000
set_option maxRecDepth 12000
variable {d : ℕ} [NeZero d] {B : Six d} {δ β : ℝ}

theorem prepare (a : Ray.Regular B δ) (hd : 1024*δ ≤ tiny 67)
    (gl : Bound B.powers (5/16*tiny 67)) (ready : Thermal.Ready B.G β) :
    Prepared B.G β := by
  intro X hx e he h
  have hp := (tiny_pos 67).le
  have he' : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (tiny_pos _).le) he
  have z : 2^32*tiny 67 ≤ e := by
    linarith only [he,show 2^32*tiny 67 = 128*tiny 42 by norm_num [tiny]]
  have g := (gain a hd gl hx (unitEnergy B X hx) (show Rates 46 (2^67) 908 58 by decide)).2
  have w := travel a hd gl (show 46 ≤ 46 by decide) hx true (Or.inl rfl)
  simp only [↓reduceIte] at w
  rw [Nat.cast_ofNat] at g
  have f : cost B.G (B.channel (ticks 46) X) ≤
      58*137*Real.sqrt (cost B.G X)*tiny 67 + 52320*tiny 67^2 := by
    linarith only [g,mul_le_mul_of_nonneg_right w hp]
  have b : hsNorm (X - B.channel (ticks 46) X) ≤ 99/2*e := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [movement a hd gl X hx,(Real.sqrt_le_iff.mp h).2,
      pow_le_pow_left₀ (by positivity) z 2,sq_nonneg (tiny 67)]
  have c : Real.sqrt (cost B.G (B.channel (ticks 46) X)) ≤ e/512 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [f,mul_le_mul h z (by positivity) he',
      pow_le_pow_left₀ (by positivity) z 2,sq_nonneg e]
  have hy : matrixOpNorm (B.channel (ticks 46) X) ≤ 1 := by
    rw [Six.channel_eq]
    exact heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  obtain ⟨Y,hY,h₁,h₂⟩ := WordPush.smooth ready hy
    (show (0:ℝ) ≤ 6 by norm_num) (by norm_num)
  exact ⟨Y,hY,(triangle X (B.channel (ticks 46) X) Y).trans (by linarith only [b,c,h₁]),h₂⟩


theorem ready (v : Refined B δ) (hd : δ ≤ tiny 77) :
    Paired B.H (tiny 65) ∧ Paired (append B.G) (tiny 57) ∧
    (Thermal.Ready B.G (tiny 56) → Prepared B.G (tiny 56)) := by
  have g := v.regular
  have p := g.oa.pos
  have a : 2^10*δ ≤ tiny 67 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (tiny_mul (by omega))
  have y : 320*δ ≤ (5/16*tiny 67) := by linarith only [a]
  have gl : Bound B.powers ((5/16*tiny 67)) := (lamp v).raise (by positivity) y
  have d : 1024*δ ≤ tiny 67 := by linarith only [a]
  exact ⟨earlyFive (r:=56) (by decide) g d gl rfl,paired g d gl,prepare g d gl⟩

omit [NeZero d] in
theorem relax (h : Paired B.H (tiny 65)) : Thermal.Ready B.H (tiny 56) := by
  obtain ⟨F,h1,ht,⟨_,a,b⟩,_⟩ := h
  have w : tiny 65 ≤ tiny 56 := tiny_anti (by decide)
  exact ⟨F,h1,ht,⟨(tiny_pos _).le,fun X hx => (a X hx).trans (add_le_add le_rfl w),
    fun X hx => (b X hx).trans w⟩⟩

#print axioms ready
#print axioms relax
end MIPStar.Connes.Phase3Obstruction.Sundial
