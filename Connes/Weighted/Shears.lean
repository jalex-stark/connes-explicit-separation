module

public import Connes.Weighted.Moves
public import Connes.RootSOS.Words

@[expose] public section
/-! Weighted positive shear laws, using the rotation scheme of
CrownShears.lean. Under sign changes we retain the right multiplier D
instead of assuming right invariance of the error. -/

namespace MIPStar.Connes.Weighted

open ThomGame.Analysis ConnesSeven Crown FiveSharp

variable {d : ℕ} {D : CMatrix d} {ε α β γ : ℝ} {x y z r x' y' z' : UnitaryMatrix d}

structure Triad (D : CMatrix d) (ε : ℝ) (x y z : UnitaryMatrix d) : Prop where
  ac : Measured D ε (ck x z) 1
  bc : Measured D ε (ck y z) 1
  ab : Measured D ε (ck x y) z

theorem swap (h : Measured D ε (ck x y) 1) :
    Measured D (3*ε) (ck y x) 1 := by
  have a := h.inv
  rwa [inv_one, show (ck x y)⁻¹ = ck y x by unfold ck; group] at a

namespace Triad

theorem mono (p : Triad D ε x y z) (h : ε ≤ α) : Triad D α x y z :=
  ⟨p.ac.mono h,p.bc.mono h,p.ab.mono h⟩

theorem turn (p : Triad D ε x y z) (a : Measured D α (ad r x) x')
    (b : Measured D β (ad r y) y') (c : Measured D γ (ad r z) z') :
    Triad D (ε + 2*disp r D + 8*(α+β+γ)) x' y' z' := by
  have u := p.ac.conj r
  have v := p.bc.conj r
  have w := p.ab.conj r
  rw [ad_ck, ad_one] at u v
  rw [ad_ck] at w
  have h1 := a.pos
  have h2 := b.pos
  have h3 := c.pos
  exact ⟨((a.comm c).symm.trans u).mono (by linarith),
    ((b.comm c).symm.trans v).mono (by linarith),
    (((a.comm b).symm.trans w).trans c).mono (by linarith)⟩

theorem back (h : Measured D ε (ck x z) 1) (hx : disp x D ≤ ε) (hz : disp z D ≤ ε) :
    Measured D (6*ε) (ad x⁻¹ z) z := by
  have a := (local_fixed h hz).symm.conj x⁻¹
  rw [ad_cancel', disp_inv] at a
  exact a.mono (by linarith only [hx])

theorem signed (p : Triad D ε x y z) (hx : disp x D ≤ ε)
    (hy : disp y D ≤ ε) (hz : disp z D ≤ ε) :
    WeightedNear D (23*ε) (ck x y⁻¹) z⁻¹ ∧
    WeightedNear D (23*ε) (ck x⁻¹ y) z⁻¹ ∧
    WeightedNear D (23*ε) (ck x⁻¹ y⁻¹) z := by
  have h0 := p.ac.pos
  have a := back p.ac hx hz
  have b := back p.bc hy hz
  refine ⟨?_, ?_, ?_⟩
  · have t := b.inv
    rw [show (ad y⁻¹ z)⁻¹ = ad y⁻¹ z⁻¹ by unfold ad; group] at t
    rw [show ck x y⁻¹ = ad y⁻¹ (ck x y)⁻¹ by unfold ck ad; group]
    exact ((p.ab.inv.conj y⁻¹).trans t).near.mono (by rw [disp_inv]; linarith)
  · have t := a.inv
    rw [show (ad x⁻¹ z)⁻¹ = ad x⁻¹ z⁻¹ by unfold ad; group] at t
    rw [show ck x⁻¹ y = ad x⁻¹ (ck x y)⁻¹ by unfold ck ad; group]
    exact ((p.ab.inv.conj x⁻¹).trans t).near.mono (by rw [disp_inv]; linarith)
  · rw [show ck x⁻¹ y⁻¹ = ad x⁻¹ (ad y⁻¹ (ck x y)) by unfold ck ad; group]
    exact ((((p.ab.conj y⁻¹).trans b).conj x⁻¹).trans a).near.mono
      (by rw [disp_inv, disp_inv]; linarith)

end Triad

namespace Basic

variable {B : Base d} (h : Basic B D ε)
include h

set_option maxHeartbeats 650000 in
theorem shear_rows (i : Fin 6) :
    Triad D (65536*ε) (B.shears i) (B.shears (RootSOS.other i).1)
      (B.shears (RootSOS.other i).2) := by
  have hp := h.pos
  have hr := h.r
  have hi : disp B.r⁻¹ D ≤ ε := by rw [disp_inv]; exact hr
  have a : Measured D (3*ε) (ad B.r B.t) B.u := Measured.refl h.u
  have b := h.turn_u
  have c : Measured D ε (ad B.r B.v) B.t := by
    rw [Base.v, ad_cancel]; exact Measured.refl h.t
  have d0 : Measured D (3*ε) (ad B.r⁻¹ B.t) B.v := Measured.refl h.v
  have e : Measured D ε (ad B.r⁻¹ B.u) B.t := by
    rw [Base.u, ad_cancel']; exact Measured.refl h.t
  have k := h.back_v
  have m := a.comm b
  have n := b.comm c
  have s := e.comm k
  have o := d0.comm e
  rw [← ad_ck] at m n s o
  have v0 : Triad D (8*ε) B.t B.u B.p :=
    ⟨h.tp.mono (by linarith), h.up.mono (by linarith), Measured.refl h.p⟩
  have v3 := v0.turn a b m
  have v4 := v0.turn d0 e o
  have v2 : Triad D (4096*ε) B.q B.p B.u :=
    ⟨(swap v3.ac).mono (by linarith), (swap h.up).mono (by linarith), h.qp.mono (by linarith)⟩
  have v5 := v2.turn n m b
  have v1 := v2.turn s o e
  fin_cases i
  · exact v0.mono (by linarith)
  · exact v1.mono (by linarith)
  · exact v2.mono (by linarith)
  · exact v3.mono (by linarith)
  · exact v4.mono (by linarith)
  · exact v5.mono (by linarith)

/-- Every signed relator in the stored encoding has small right-weighted error. -/
theorem relator (i : Fin 6) (t : ℕ) :
    WeightedNear D (2^21*ε) (RootSOS.ev B.shears (RootSOS.law i t)) 1 := by
  have h0 := h.pos
  have a := h.shear_rows i
  have m (j : Fin 6) := (h.moveShears j).trans (show 12*ε ≤ 65536*ε by linarith)
  obtain ⟨p,q,v⟩ := a.signed (m _) (m _) (m _)
  have tail {x y : UnitaryMatrix d} {t' : ℝ}
      (u : WeightedNear D t' x y) (hy : disp y D ≤ 65536*ε)
      (hu : t' ≤ 23*(65536*ε)) : WeightedNear D (2^21*ε) (x*y⁻¹) 1 := by
    have w := u.right y⁻¹
    rw [mul_inv_cancel, disp_inv] at w
    exact w.mono (by linarith)
  have ti {x y : UnitaryMatrix d} (u : WeightedNear D (23*(65536*ε)) x y⁻¹)
      (hy : disp y D ≤ 65536*ε) : WeightedNear D (2^21*ε) (x*y) 1 := by
    have w := u.right y
    rw [inv_mul_cancel] at w
    exact w.mono (by linarith)
  have eqc (x y : UnitaryMatrix d) : RootSOS.comm x y = ck x y := (formula x y).symm
  unfold RootSOS.law
  dsimp only
  split <;> simp only [RootSOS.ev_append, RootSOS.ev_wc, RootSOS.ev_single,
    RootSOS.letter_flip, RootSOS.letter_pos, eqc]
  · exact a.ac.near.mono (by linarith)
  · exact a.bc.near.mono (by linarith)
  · exact tail a.ab.near (m _) (by linarith)
  · exact ti p (m _)
  · exact ti q (m _)
  · exact tail v (m _) le_rfl

#print axioms relator

end Basic
end MIPStar.Connes.Weighted
