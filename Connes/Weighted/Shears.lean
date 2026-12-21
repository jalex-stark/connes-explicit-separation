import Connes.Weighted.Moves
import Connes.RootSOS.Words

/-! Weighted positive shear laws, using the rotation scheme of
CrownShears.lean. Under sign changes we retain the right multiplier D
instead of assuming right invariance of the error. -/

namespace MIPStar.Connes.Weighted

open AltPort ConnesSeven Crown FiveSharp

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

end Basic
end MIPStar.Connes.Weighted
