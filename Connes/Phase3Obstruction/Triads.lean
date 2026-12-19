import Connes.Phase3Obstruction.Signs

/-!
Sharpen the shear triangle construction from Accel.Triads.
Swapping the letters of a commutator with target one preserves
its error. During conjugations use the displacement of each letter.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown ConnesSeven Weighted FiveSharp Accel
set_option maxHeartbeats 900000
variable {d : ℕ} {B : Base d} {D : CMatrix d} {ε α β γ u t : ℝ}
    {x y z r x' y' z' : UnitaryMatrix d}

theorem flipOne (h : Measured D ε (ck x y) 1) : Measured D ε (ck y x) 1 := by
  have q := h.near.symm.left (ck x y)⁻¹
  rw [mul_one,inv_mul_cancel] at q
  rw [show ck y x = (ck x y)⁻¹ by unfold ck; group]
  exact ⟨q,by rw [disp_inv]; exact h.dx,h.dy⟩

theorem adjust (a : Measured D α x x') (b : Measured D β y y')
    (hx : disp x D ≤ t) (hy : disp y D ≤ t)
    (hx' : disp x' D ≤ t) (hy' : disp y' D ≤ t) :
    Measured D (2*α + 2*β + 10*t) (ck x y) (ck x' y') := by
  have hp := (disp_pos _ _).trans hx
  exact ⟨(comm_pair a.near b.near).mono (by linarith only [hx,hy]),
    (disp_ck _ _ _).trans (by linarith only [hx,hy,a.pos,b.pos,hp]),
    (disp_ck _ _ _).trans (by linarith only [hx',hy',a.pos,b.pos,hp])⟩

theorem turnSmall (p : Triad D u x y z) (a : Measured D α (ad r x) x')
    (b : Measured D β (ad r y) y') (c : Measured D γ (ad r z) z')
    (hr : disp r D ≤ ε)
    (hx : disp x D ≤ 12*ε) (hy : disp y D ≤ 12*ε) (hz : disp z D ≤ 12*ε)
    (hx' : disp x' D ≤ 12*ε) (hy' : disp y' D ≤ 12*ε) (hz' : disp z' D ≤ 12*ε) :
    Triad D (u+2*α+2*β+2*γ+142*ε) x' y' z' := by
  have q := p.ac.conj r
  have v := p.bc.conj r
  have w := p.ab.conj r
  rw [ad_ck,ad_one] at q v
  rw [ad_ck] at w
  have h : 12*ε ≤ 14*ε := by linarith only [(disp_pos _ _).trans hr]
  have X : disp (ad r x) D ≤ 14*ε := (ad_disp _ _ _).trans (by linarith only [hr,hx])
  have Y : disp (ad r y) D ≤ 14*ε := (ad_disp _ _ _).trans (by linarith only [hr,hy])
  have Z : disp (ad r z) D ≤ 14*ε := (ad_disp _ _ _).trans (by linarith only [hr,hz])
  exact ⟨((adjust a c X Z (hx'.trans h) (hz'.trans h)).symm.trans q).mono
      (by linarith only [hr,b.pos]),
    ((adjust b c Y Z (hy'.trans h) (hz'.trans h)).symm.trans v).mono
      (by linarith only [hr,a.pos]),
    (((adjust a b X Y (hx'.trans h) (hy'.trans h)).symm.trans w).trans c).mono
      (by linarith only [hr,c.pos])⟩

theorem rowsSmall (h : Raw B D ε) (i : Fin 6) :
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
  have m := adjust a b (a.dx.trans hm) bt (a.dy.trans hm) (h.v.trans hm)
  have n := adjust b c bt (c.dx.trans hl) (h.v.trans hm) (c.dy.trans hl)
  have s := adjust e k (e.dx.trans hl) kt (e.dy.trans hl) (h.u.trans hm)
  have o := adjust d0 e (d0.dx.trans hm) (e.dx.trans hl) (d0.dy.trans hm) (e.dy.trans hl)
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
end MIPStar.Connes.Phase3Obstruction.Central
