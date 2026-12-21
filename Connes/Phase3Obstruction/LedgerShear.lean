import Connes.Phase3Obstruction.HaloPick
import Connes.Phase3Obstruction.RayFinish
import Connes.Phase3Obstruction.CometTotal
import Connes.Phase3Obstruction.MercurySix

/-! Isolate the Raw fields used only for the shears. Adapt Accel.Moves,
Accel.Walk and Triads, keeping the same coefficients on those fields. -/
namespace MIPStar.Connes.Phase3Obstruction.Ledger
open AltPort Crown ConnesSeven Weighted FiveSharp Accel
set_option maxHeartbeats 900000
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d}

structure Shear (B : Base d) (D : CMatrix d) (ε : ℝ) : Prop where
  r : disp B.r D ≤ ε
  t : disp B.t D ≤ ε
  cycle : Measured D (6*ε) (B.r^3) 1
  tp : Measured D (1400*ε) (ck B.t B.p) 1
  up : Measured D (1400*ε) (ck B.u B.p) 1
  qp : Measured D (2500*ε) (ck B.q B.p) B.u

namespace Shear
variable (h : Shear B D ε)
include h

theorem pos : 0 ≤ ε := (disp_pos _ _).trans h.r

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

theorem moveShears (i : Fin 6) : disp (B.shears i) D ≤ 12*ε := by
  have hp := h.pos
  fin_cases i
  · exact h.t.trans (by linarith)
  · exact h.p.trans (by linarith)
  · exact h.q
  · exact h.u.trans (by linarith)
  · exact h.v.trans (by linarith)
  · exact h.vt.trans (by linarith)

theorem turn_u : Measured D (41*ε) (ad B.r B.u) B.v :=
  (cycle_fwd h.cycle h.t).mono (by linarith only [h.r])

theorem back_v : Measured D (113*ε) (ad B.r⁻¹ B.v) B.u :=
  (cycle_rev h.cycle h.t).mono (by linarith only [h.r])

open RootSOS RootSOS.Witness

theorem moved_word (w : Word) : disp (ev B.shears w) D ≤ w.length * (12*ε) := by
  induction w with
  | nil => simp [ev_nil, disp_one]
  | cons i w ih =>
    have hi : disp (letter B.shears i) D ≤ 12*ε := by
      unfold letter
      split
      · exact h.moveShears _
      split
      · rw [disp_inv]; exact h.moveShears _
      · rw [disp_one]; linarith only [h.pos]
    rw [ev_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (disp_mul _ _ _).trans (add_le_add hi ih)

theorem moved_short (w : Word) (hw : w.length ≤ 19) :
    disp (ev B.shears w) D ≤ 228*ε := by
  have hl : (w.length : ℝ) ≤ 19 := by exact_mod_cast hw
  exact (h.moved_word w).trans ((mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 12*ε by linarith only [h.pos])).trans_eq (by ring))

end Shear

open Central (adjust turnSmall flipOne)

theorem rowsSmall (h : Shear B D ε) (i : Fin 6) :
    Triad D (3400*ε) (B.shears i) (B.shears (RootSOS.other i).1)
      (B.shears (RootSOS.other i).2) := by
  have hp := h.pos
  have hr := h.r
  have hi : disp B.r⁻¹ D ≤ ε := by rw [disp_inv]; exact hr
  have a : Measured D (3*ε) (ad B.r B.t) B.u := Measured.refl h.u
  have b := h.turn_u
  have c : Measured D ε (ad B.r B.v) B.t := by
    rw [Base.v,ad_cancel]; exact Measured.refl h.t
  have d0 : Measured D (3*ε) (ad B.r⁻¹ B.t) B.v := Measured.refl h.v
  have e : Measured D ε (ad B.r⁻¹ B.u) B.t := by
    rw [Base.u,ad_cancel']; exact Measured.refl h.t
  have k := h.back_v
  have bt : disp (ad B.r B.u) D ≤ 5*ε := (ad_disp _ _ _).trans (by linarith only [hr,h.u])
  have kt : disp (ad B.r⁻¹ B.v) D ≤ 5*ε := (ad_disp _ _ _).trans (by linarith only [hi,h.v])
  have hl : ε ≤ 5*ε := by linarith
  have hm : 3*ε ≤ 5*ε := by linarith
  have m := Central.adjust a b (a.dx.trans hm) bt (a.dy.trans hm) (h.v.trans hm)
  have n := Central.adjust b c bt (c.dx.trans hl) (h.v.trans hm) (c.dy.trans hl)
  have s := Central.adjust e k (e.dx.trans hl) kt (e.dy.trans hl) (h.u.trans hm)
  have o := Central.adjust d0 e (d0.dx.trans hm) (e.dx.trans hl) (d0.dy.trans hm) (e.dy.trans hl)
  rw [← ad_ck] at m n s o
  have v0 : Triad D (1400*ε) B.t B.u B.p :=
    ⟨h.tp, h.up, Measured.refl (h.p.trans (by linarith))⟩
  have ht := h.moveShears 0
  have hu := h.moveShears 3
  have hv := h.moveShears 4
  have hq := h.moveShears 2
  have hx := h.moveShears 5
  have hw := h.moveShears 1
  have v3 := turnSmall v0 a b m hr ht hu hw hu hv hq
  have v4 := turnSmall v0 d0 e o hi ht hu hw hv ht hx
  have v2 : Triad D (2500*ε) B.q B.p B.u :=
    ⟨(flipOne v3.ac).mono (by linarith), (flipOne h.up).mono (by linarith), h.qp⟩
  have v5 := turnSmall v2 n m b hr hq hw hu hx hq hv
  have v1 := turnSmall v2 s o e hi hq hw hu hw hx ht
  fin_cases i
  · exact v0.mono (by linarith)
  · exact v1.mono (by linarith)
  · exact v2.mono (by linarith)
  · exact v3.mono (by linarith)
  · exact v4.mono (by linarith)
  · exact v5.mono (by linarith)

#print axioms rowsSmall
end MIPStar.Connes.Phase3Obstruction.Ledger
