import Connes.Weighted.Moves
import Deprecated.Connes.Weighted.Relations

/-! Declarations formerly in `Connes.Weighted.Moves` that no main theorem uses. -/

/-! Displacements of all named generators, the rotation, and the
auxiliary unitary z on the original weight. -/

namespace MIPStar.Connes.Weighted.Basic

open AltPort ConnesSeven Crown

variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d} (h : Basic B D ε)
include h

theorem p : disp B.p D ≤ 8*ε :=
  (disp_ck _ _ _).trans (by linarith only [h.t, h.u])

theorem q : disp B.q D ≤ 12*ε :=
  (disp_ck _ _ _).trans (by linarith only [h.u, h.v])

theorem vt : disp (ck B.v B.t) D ≤ 8*ε :=
  (disp_ck _ _ _).trans (by linarith only [h.v, h.t])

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

theorem turn_u : Measured D (11*ε) (ad B.r B.u) B.v :=
  (cycle_fwd h.cycle h.t).mono (by linarith only [h.r])

theorem back_v : Measured D (23*ε) (ad B.r⁻¹ B.v) B.u :=
  (cycle_rev h.cycle h.t).mono (by linarith only [h.r])

#print axioms movePowers
#print axioms moveShears

end MIPStar.Connes.Weighted.Basic
