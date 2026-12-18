module

public import Connes.HeatPolar

@[expose] public section
/-! HEAT §4. The averaged matrix has small displacement under the last
four entries. Use the new pairing only on those four terms. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Weighted
open Accel (Global)

variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

structure Control (B : Six d) (δ : ℝ) (s : ℕ) : Prop where
  a : Series B.H B.powers δ
  m : Moves B δ
  hd : 256*δ ≤ tiny s
  lim : s ≤ 108
  u : Global B.powers (tiny s)
  v : Global B.shears (tiny s)
  avg : ∀ {X : CMatrix d} {w : ℝ}, matrixOpNorm X ≤ 1 →
    disp B.t X ≤ w → disp B.u X ≤ w → disp B.v X ≤ w →
    SixGap.Other B (rotateMap B.r X) (w+4*δ)

namespace Control
variable (g : Control B δ s) (hn : n = 2^14) (Z : CMatrix d) (hz : matrixOpNorm Z ≤ 1)
include g hn hz

theorem start (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (B.half n Z) ≤ 100*tiny s := by
  let W := heat B.shears n Z
  have hw := root hn g.v g.lim hz
  have a (j : Fin 6) : disp (B.shears j) W ≤ 75*tiny s := by
    have u := disp_le_sqrt B.shears W j (k:=5) (by norm_num) (by norm_num)
    change Real.sqrt (cost B.shears W) ≤ _ at hw
    linarith only [hw,u]
  have y := g.avg (heat_op _ _ hz) (a 0) (a 3) (a 4)
  have t : 75*tiny s+4*δ ≤ 100*tiny s := by linarith only [g.hd,tiny_pos s]
  fin_cases i
  · exact y.1.trans t
  · exact y.2.1.trans t
  · exact y.2.2.1.trans t
  · exact y.2.2.2.trans t

theorem lamp_energy : Real.sqrt (cost B.powers (B.channel n Z)) ≤ 15*tiny s := by
  rw [Six.channel_eq]
  exact root hn g.u g.lim (rotate_op _ (heat_op _ _ hz))

theorem other_length (i : Fin 4) :
    length B.powers n (act (B.G (Fin.natAdd 5 i))⁻¹ (B.channel n Z)) +
      length B.powers n (B.channel n Z) ≤ 28000*tiny s := by
  let Y := B.channel n Z
  let x := B.G (Fin.natAdd 5 i)
  have hy : matrixOpNorm Y ≤ 1 := heat_op _ _ (rotate_op _ (heat_op _ _ hz))
  have hq := (tiny_pos s).le
  have p := g.lamp_energy hn Z hz
  have l := g.m.lifted g.a g.hd hy p i
  have hw : matrixOpNorm (act x⁻¹ Y) ≤ 1 := (act_op _ _).le.trans hy
  change Real.sqrt (cost B.powers Y) ≤ _ at p
  change Real.sqrt (cost B.powers (act x⁻¹ Y)) ≤ _ at l
  change length B.powers n (act x⁻¹ Y) + length B.powers n Y ≤ _
  linarith only [p,l,short hn g.u hq Y hy,short hn g.u hq _ hw,hq]

theorem crossing (i : Fin 4) :
    disp (B.G (Fin.natAdd 5 i)) (B.channel n Z)^2 ≤
      8800000*Real.sqrt (cost B.G Z)*tiny s + 240000000*tiny s^2 := by
  have b := (reach hn g.a g.u g.v g.hd Z hz).2
  rw [Six.channel_eq]
  exact mixed (disp_pos _ _) (length_pos _ _ _) (add_nonneg (length_pos _ _ _) (length_pos _ _ _))
    (Real.sqrt_nonneg _) (tiny_pos s).le (polar _) (g.start hn Z hz i) b (g.other_length hn Z hz i)

#print axioms crossing
end Control
end MIPStar.Connes.Heat
