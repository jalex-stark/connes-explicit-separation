module

public import Connes.HeatMove

@[expose] public section
/-! HEAT §3. Transfer of the sum of the five squares through a positive shear. -/
namespace MIPStar.Connes.Heat.Moves
open ThomGame.Analysis Crown Weighted ConnesSeven

variable {d : ℕ} {B : Six d} {X : CMatrix d} {δ : ℝ} (g : Moves B δ)
include g

theorem shear (hx : matrixOpNorm X ≤ 1) :
    speed B.H (act B.t⁻¹ X) ≤ 9*speed B.H X + 5*δ := by
  apply exception g.cycle.pos 3
  · rw [disp_ad]
    change disp (ad B.t B.d1) X ≤ _
    linarith only [g.move.disp hx,
      disp_ck (ck B.c B.a) (ck B.b B.d1) X,disp_ck B.c B.a X,
      disp_ck B.b B.d1 X,four_sum B X]
  intro i hi
  rw [disp_ad]
  have h : Near δ (ck B.t (B.H i)) 1 := by
    fin_cases i
    · exact g.ta
    · exact g.tb
    · exact g.tc
    · exact (hi rfl).elim
    · exact g.te
  exact (Near.ad_self.mpr (Near.ck_one.mp h)).disp hx

theorem orbit (hx : matrixOpNorm X ≤ 1) (i : Fin 4) :
    speed B.H (act (B.G (Fin.natAdd 5 i))⁻¹ X) ≤ 9*speed B.H X + 205*δ := by
  have h := g.cycle.pos
  have z := speed_pos B.H X
  have m (x : UnitaryMatrix d) (Y : CMatrix d) (hy : matrixOpNorm Y ≤ 1) :
      matrixOpNorm (act x Y) ≤ 1 := (act_op _ _).le.trans hy
  fin_cases i
  · exact (g.rotate hx).trans (by linarith)
  · exact (g.shear hx).trans (by linarith)
  · change speed B.H (act (ad B.r B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,act_mul,act_mul]
    have u := m B.r⁻¹ X hx
    have v := m B.t⁻¹ _ u
    linarith only [g.rotate hx,g.shear u,g.back v]
  · change speed B.H (act (ad B.r⁻¹ B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,act_mul,act_mul]
    have u := m B.r X hx
    have v := m B.t⁻¹ _ u
    linarith only [g.back hx,g.shear u,g.rotate v]

theorem lifted (a : Series B.H B.powers δ) {q : ℝ} (hd : 256*δ ≤ q)
    (hx : matrixOpNorm X ≤ 1) (h : Real.sqrt (cost B.powers X) ≤ 15*q) (i : Fin 4) :
    Real.sqrt (cost B.powers (act (B.G (Fin.natAdd 5 i))⁻¹ X)) ≤ 1574*q := by
  have hp := g.cycle.pos
  have hq : 0 ≤ q := by linarith only [hd,hp]
  let Y := act (B.G (Fin.natAdd 5 i))⁻¹ X
  have hu : matrixOpNorm Y ≤ 1 := (act_op _ _).le.trans hx
  have ht : speed B.H X ≤ 138*q := Real.sqrt_le_iff.mpr ⟨by positivity,a.after h⟩
  have hs : speed B.H Y ≤ 1243*q := (g.orbit hx i).trans (by linarith only [ht,hd,hp])
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by
    linarith only [a.upper Y hu,pow_le_pow_left₀ (speed_pos _ _) hs 2,speed_sq B.H Y,
      pow_le_pow_left₀ (by positivity) hd 2,sq_nonneg q]⟩

#print axioms orbit
#print axioms lifted
end MIPStar.Connes.Heat.Moves
