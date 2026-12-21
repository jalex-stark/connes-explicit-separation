import Connes.Weighted.Inputs
import Connes.Weighted.Relations

/-! Displacements of all named generators, the rotation, and the
auxiliary unitary z on the original weight. -/

namespace MIPStar.Connes.Weighted.Basic

open AltPort ConnesSeven Crown

variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d} (h : Basic B D ε)
include h

theorem pos : 0 ≤ ε := h.cycle.pos

theorem b : disp B.b D ≤ 3*ε :=
  (ad_disp _ _ _).trans (by linarith only [h.y, h.a])

theorem c : disp B.c D ≤ 5*ε :=
  (ad_disp _ _ _).trans (by linarith only [h.y, h.b])

theorem z : disp B.z D ≤ 3*ε := by
  apply (disp_pow B.y 3 D).trans
  norm_num
  linarith only [h.y]

theorem d1 : disp B.d1 D ≤ 7*ε :=
  (ad_disp _ _ _).trans (by linarith only [h.r, h.c])

theorem e : disp B.e D ≤ 7*ε :=
  (ad_disp _ _ _).trans (by rw [disp_inv]; linarith only [h.r, h.c])

theorem u : disp B.u D ≤ 3*ε :=
  (ad_disp _ _ _).trans (by linarith only [h.r, h.t])

theorem v : disp B.v D ≤ 3*ε :=
  (ad_disp _ _ _).trans (by rw [disp_inv]; linarith only [h.r, h.t])

theorem moveH (i : Fin 5) : disp (B.H i) D ≤ 7*ε := by
  have hp := h.pos
  fin_cases i
  · exact h.a.trans (by linarith)
  · exact h.b.trans (by linarith)
  · exact h.c.trans (by linarith)
  · exact h.d1
  · exact h.e

theorem moveG (i : Fin 9) : disp (B.G i) D ≤ 7*ε := by
  have hp := h.pos
  fin_cases i
  · exact h.moveH 0
  · exact h.moveH 1
  · exact h.moveH 2
  · exact h.moveH 3
  · exact h.moveH 4
  · exact h.r.trans (by linarith)
  · exact h.t.trans (by linarith)
  · exact h.u.trans (by linarith)
  · exact h.v.trans (by linarith)

theorem ra_fix : Measured D (4*ε) (ad B.r B.a) B.a :=
  (local_fixed h.ra h.a).mono (by linarith)

theorem rb_fix : Measured D (10*ε) (ad B.r B.b) B.b :=
  (local_fixed h.rb h.b).mono (by linarith)

theorem ra_back : Measured D (6*ε) (ad B.r⁻¹ B.a) B.a := by
  have m := h.ra_fix.symm.conj B.r⁻¹
  rw [ad_cancel', disp_inv] at m
  exact m.mono (by linarith only [h.r])

theorem rb_back : Measured D (12*ε) (ad B.r⁻¹ B.b) B.b := by
  have m := h.rb_fix.symm.conj B.r⁻¹
  rw [ad_cancel', disp_inv] at m
  exact m.mono (by linarith only [h.r])

theorem turn_d : Measured D (23*ε) (ad B.r B.d1) B.e :=
  (cycle_fwd h.cycle h.c).mono (by linarith only [h.r])

theorem back_e : Measured D (35*ε) (ad B.r⁻¹ B.e) B.d1 :=
  (cycle_rev h.cycle h.c).mono (by linarith only [h.r])

end MIPStar.Connes.Weighted.Basic
