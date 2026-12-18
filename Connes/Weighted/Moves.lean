module

public import Connes.Weighted.Inputs
public import Connes.Weighted.Relations

@[expose] public section
/-! Displacements of all named generators, the rotation, and the
auxiliary unitary z on the original weight. -/

namespace MIPStar.Connes.Weighted.Basic

open ThomGame.Analysis ConnesSeven Crown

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

theorem p : disp B.p D ≤ 8*ε :=
  (disp_ck _ _ _).trans (by linarith only [h.t, h.u])

theorem q : disp B.q D ≤ 12*ε :=
  (disp_ck _ _ _).trans (by linarith only [h.u, h.v])

theorem vt : disp (ck B.v B.t) D ≤ 8*ε :=
  (disp_ck _ _ _).trans (by linarith only [h.v, h.t])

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

theorem movePowers (i : Fin 95) : disp (B.powers i) D ≤ 128*ε := by
  unfold Base.powers
  apply (disp_pow _ _ _).trans
  have hl : (((Base.index.symm i).2.val : ℕ) : ℝ) ≤ 18 := by
    exact_mod_cast Nat.le_of_lt_succ ((Base.index.symm i).2.val_lt)
  have ht := mul_le_mul hl (h.moveH (Base.index.symm i).1) (disp_pos _ _) (by norm_num)
  linarith only [ht,h.pos]

theorem moveShears (i : Fin 6) : disp (B.shears i) D ≤ 12*ε := by
  have hp := h.pos
  fin_cases i
  · exact h.t.trans (by linarith)
  · exact h.p.trans (by linarith)
  · exact h.q
  · exact h.u.trans (by linarith)
  · exact h.v.trans (by linarith)
  · exact h.vt.trans (by linarith)

theorem za_fix : Measured D (4*ε) (ad B.z B.a) B.a :=
  (local_fixed h.za h.a).mono (by linarith)

theorem wrap_a : Measured D (4*ε) (ad B.y B.c) B.a := by
  rw [show ad B.y B.c = ad B.z B.a by
    simp only [Base.c, Base.b, Base.z, ad, pow_succ, pow_zero,
      one_mul, mul_inv_rev, mul_assoc]]
  exact h.za_fix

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

theorem turn_u : Measured D (11*ε) (ad B.r B.u) B.v :=
  (cycle_fwd h.cycle h.t).mono (by linarith only [h.r])

theorem back_v : Measured D (23*ε) (ad B.r⁻¹ B.v) B.u :=
  (cycle_rev h.cycle h.t).mono (by linarith only [h.r])

theorem turn_d : Measured D (23*ε) (ad B.r B.d1) B.e :=
  (cycle_fwd h.cycle h.c).mono (by linarith only [h.r])

theorem back_e : Measured D (35*ε) (ad B.r⁻¹ B.e) B.d1 :=
  (cycle_rev h.cycle h.c).mono (by linarith only [h.r])

#print axioms movePowers
#print axioms moveShears

end MIPStar.Connes.Weighted.Basic
