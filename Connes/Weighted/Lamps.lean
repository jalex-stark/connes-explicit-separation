module

public import Connes.Weighted.Moves

@[expose] public section
/-! Weighted form of the rotations and the ten unordered lamp pairs of
CrownPairs.lean. After this step the five-power gap uses only the
right-weighted section tests of FiveSharp. -/

namespace MIPStar.Connes.Weighted

open Crown ConnesSeven ThomGame.Analysis FiveSharp

variable {d : ℕ} {D : CMatrix d} {x y r x' y' : UnitaryMatrix d} {ε α β : ℝ}

structure LocalPair (D : CMatrix d) (ε : ℝ) (x y : UnitaryMatrix d) : Prop where
  first : Measured D ε (ck (ck x y) x) 1
  second : Measured D ε (ck (ck x y) y) 1

namespace LocalPair

theorem mono (p : LocalPair D ε x y) (h : ε ≤ α) : LocalPair D α x y :=
  ⟨p.first.mono h, p.second.mono h⟩

theorem symm (p : LocalPair D ε x y) :
    LocalPair D (3*ε + 2*disp (ck x y) D) y x := by
  constructor <;> rw [show ck y x = (ck x y)⁻¹ by unfold ck; group]
  · exact inverse_first p.second
  · exact inverse_first p.first

theorem diag (D : CMatrix d) (x : UnitaryMatrix d) : LocalPair D 0 x x := by
  constructor <;>
    rw [show ck x x = 1 by rw [ck, mul_inv_cancel],
      show ck (1 : UnitaryMatrix d) x = 1 by simp [ck]] <;>
    exact Measured.one D

theorem of_comm (h : Measured D ε (ck x y) 1) (hx : disp x D ≤ α)
    (hy : disp y D ≤ α) : LocalPair D (6*ε + 8*α) x y := by
  have m (z : UnitaryMatrix d) (hz : disp z D ≤ α) :
      Measured D (6*ε + 8*α) (ck (ck x y) z) 1 := by
    simpa only [show ck (1 : UnitaryMatrix d) z = 1 by simp [ck]] using
      h.comm (Measured.refl hz)
  exact ⟨m x hx, m y hy⟩

theorem rotate (p : LocalPair D ε x y) (a : Measured D α (ad r x) x')
    (b : Measured D β (ad r y) y') :
    LocalPair D (ε + 2*disp r D + 60*(α+β)) x' y' := by
  have u := p.first.conj r
  have v := p.second.conj r
  simp only [ad_ck, ad_one] at u v
  exact ⟨(((a.comm b).comm a).symm.trans u).mono (by linarith only [a.pos,b.pos]),
    (((a.comm b).comm b).symm.trans v).mono (by linarith only [a.pos,b.pos])⟩

end LocalPair

namespace Basic

variable {B : Base d} (h : Basic B D ε)
include h

theorem pow_b : Measured D (3*ε) (B.b^19) 1 := by
  have m := h.order.conj B.y
  rw [ad_pow, ad_one] at m
  exact m.mono (by linarith only [h.y])

theorem pow_c : Measured D (5*ε) (B.c^19) 1 := by
  have m := h.pow_b.conj B.y
  rw [ad_pow, ad_one] at m
  exact m.mono (by linarith only [h.y])

theorem orders (i : Fin 5) : Measured D (7*ε) ((B.H i)^19) 1 := by
  have hp := h.pos
  fin_cases i
  · exact h.order.mono (by linarith)
  · exact h.pow_b.mono (by linarith)
  · exact h.pow_c.mono (by linarith)
  · have m := h.pow_c.conj B.r
    rw [ad_pow, ad_one] at m
    exact m.mono (by linarith only [h.r])
  · have m := h.pow_c.conj B.r⁻¹
    rw [ad_pow, ad_one, disp_inv] at m
    exact m.mono (by linarith only [h.r])

theorem ab : LocalPair D ε B.a B.b := ⟨h.na,h.nb⟩

theorem bc : LocalPair D (483*ε) B.b B.c :=
  (h.ab.rotate (r := B.y) (Measured.refl h.b) (Measured.refl h.c)).mono (by linarith only [h.y])

theorem ca : LocalPair D (1025*ε) B.c B.a :=
  (h.bc.rotate (r := B.y) (Measured.refl h.c) h.wrap_a).mono (by linarith only [h.y])

set_option maxHeartbeats 800000 in
theorem pairs (i j : Fin 5) : LocalPair D (16384*ε) (B.H i) (B.H j) := by
  have hp := h.pos
  have cb : LocalPair D (1481*ε) B.c B.b :=
    h.bc.symm.mono (by linarith only [disp_ck B.b B.c D,h.b,h.c])
  have da := h.ca.rotate (r := B.r) (Measured.refl h.d1) h.ra_fix
  have db := cb.rotate (r := B.r) (Measured.refl h.d1) h.rb_fix
  have ea := h.ca.rotate (r := B.r⁻¹) (Measured.refl h.e) h.ra_back
  have eb := cb.rotate (r := B.r⁻¹) (Measured.refl h.e) h.rb_back
  have cd := LocalPair.of_comm h.cd (h.c.trans (show 5*ε ≤ 7*ε by linarith)) h.d1
  have de := cd.rotate (r := B.r) (Measured.refl h.d1) h.turn_d
  have ce : Measured D (5*ε) (ad B.r⁻¹ B.d1) B.c := by
    rw [Base.d1, ad_cancel']; exact Measured.refl h.c
  have ec := cd.rotate (r := B.r⁻¹) (Measured.refl h.e) ce
  have both (a b : Fin 5) {t : ℝ} (p : LocalPair D t (B.H a) (B.H b))
      (u : t ≤ 4096*ε) : LocalPair D (16384*ε) (B.H a) (B.H b) ∧
      LocalPair D (16384*ε) (B.H b) (B.H a) :=
    ⟨p.mono (by linarith), p.symm.mono (by
      linarith only [u,hp,disp_ck (B.H a) (B.H b) D,h.moveH a,h.moveH b])⟩
  have hr := h.r
  have hi : disp B.r⁻¹ D ≤ ε := by rw [disp_inv]; exact hr
  have a1 := both 0 1 h.ab (by linarith)
  have a2 := both 1 2 h.bc (by linarith)
  have a3 := both 2 0 h.ca (by linarith)
  have a4 := both 3 0 da (by linarith)
  have a5 := both 3 1 db (by linarith)
  have a6 := both 4 0 ea (by linarith)
  have a7 := both 4 1 eb (by linarith)
  have a8 := both 2 3 cd (by linarith)
  have a9 := both 3 4 de (by linarith)
  have a10 := both 4 2 ec (by linarith)
  have dd (x : UnitaryMatrix d) := (LocalPair.diag D x).mono (show 0 ≤ 16384*ε by linarith)
  fin_cases i <;> fin_cases j
  · exact dd _
  · exact a1.1
  · exact a3.2
  · exact a4.2
  · exact a6.2
  · exact a1.2
  · exact dd _
  · exact a2.1
  · exact a5.2
  · exact a7.2
  · exact a3.1
  · exact a2.2
  · exact dd _
  · exact a8.1
  · exact a10.2
  · exact a4.1
  · exact a5.1
  · exact a8.2
  · exact dd _
  · exact a9.1
  · exact a6.1
  · exact a7.1
  · exact a10.1
  · exact a9.2
  · exact dd _

theorem local19 (i j : Fin 5) : WeightedLocal D (16384*ε) (B.H i) (B.H j) := by
  have hle : 7*ε ≤ 16384*ε := by linarith only [h.pos]
  exact ⟨(h.moveH i).trans hle, (h.moveH j).trans hle, (h.orders i).near.mono hle,
    (h.orders j).near.mono hle, (h.pairs i j).first.near, (h.pairs i j).second.near⟩

#print axioms local19

end Basic
end MIPStar.Connes.Weighted
