module

public import Connes.Accel.Moves

@[expose] public section
/-! Cyclic transfer of the two centrality laws. The first generator
in a rotation is exact. A comparison with the identity also survives
inversion with its original right-weighted tolerance. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted ConnesSeven FiveSharp
variable {d : ℕ} {D : CMatrix d} {ε α β γ : ℝ}
  {x y y' r : UnitaryMatrix d}

structure Pair (D : CMatrix d) (ε : ℝ) (x y : UnitaryMatrix d) : Prop where
  first : WeightedNear D ε (ck (ck x y) x) 1
  second : WeightedNear D ε (ck (ck x y) y) 1

theorem ad_move (h : WeightedNear D ε x 1) (r : UnitaryMatrix d) :
    WeightedNear D (ε+2*disp r D) (ad r x) 1 := by
  have e := (h.left r).right r⁻¹
  rwa [mul_one,mul_inv_cancel,disp_inv] at e

theorem invert_left (h : WeightedNear D ε (ck x y) 1) :
    WeightedNear D (ε+2*disp x D) (ck x⁻¹ y) 1 := by
  have v : WeightedNear D ε (ck x y)⁻¹ 1 := by
    simpa only [mul_one,inv_mul_cancel] using h.symm.left (ck x y)⁻¹
  have t := ad_move v x⁻¹
  rwa [disp_inv,show ad x⁻¹ (ck x y)⁻¹ = ck x⁻¹ y by unfold ck ad; group] at t

namespace Pair

theorem mono (p : Pair D ε x y) (h : ε ≤ α) : Pair D α x y :=
  ⟨p.first.mono h,p.second.mono h⟩

theorem diag (D : CMatrix d) (x : UnitaryMatrix d) : Pair D 0 x x :=
  let t := LocalPair.diag D x
  ⟨t.first.near,t.second.near⟩

theorem swap (p : Pair D ε x y) : Pair D (ε + 2*disp (ck x y) D) y x := by
  constructor <;> rw [show ck y x = (ck x y)⁻¹ by unfold ck; group]
  · exact invert_left p.second
  · exact invert_left p.first

theorem rotate (p : Pair D ε x y)
    (a : disp (ad r x) D ≤ α) (b : WeightedNear D β (ad r y) y')
    (c : disp (ad r y) D ≤ γ) :
    Pair D (ε + 2*disp r D + 6*β + 22*α + 26*γ) (ad r x) y' := by
  have u := ad_move p.first r
  have v := ad_move p.second r
  simp only [ad_ck] at u v
  have h := WeightedNear.refl D (ad r x)
  have t := comm_pair h b
  have z := disp_ck (ad r x) (ad r y) D
  have hb := b.pos
  have ha := (disp_pos _ _).trans a
  have hc := (disp_pos _ _).trans c
  exact ⟨((comm_pair t h).symm.trans u).mono (by linarith only [z,a,c,hb,hc]),
    ((comm_pair t b).symm.trans v).mono (by linarith only [z,a,c,ha])⟩

end Pair

namespace Raw
variable {B : Base d} (h : Raw B D ε)
include h

theorem bc : Pair D (170*ε) B.b B.c := by
  have u := ad_move h.na.near B.y
  have v := ad_move h.nb.near B.y
  simp only [ad_ck] at u v
  exact ⟨u.mono (by linarith only [h.y]),v.mono (by linarith only [h.y])⟩

theorem ca : Pair D (698*ε) B.c B.a :=
  (h.bc.rotate h.c h.wrap_a.near ((ad_disp _ _ _).trans
    (show _ ≤ 7*ε by linarith only [h.y,h.c]))).mono (by linarith only [h.y])

theorem cd_pair : Pair D (418*ε) B.c B.d1 := by
  have t (x : UnitaryMatrix d) (hx : disp x D ≤ 7*ε) :
      WeightedNear D (418*ε) (ck (ck B.c B.d1) x) 1 := by
    have m := comm_pair h.cd.near (WeightedNear.refl D x)
    rw [show ck (1 : UnitaryMatrix d) x = 1 by simp [ck]] at m
    exact m.mono (by linarith only [disp_ck B.c B.d1 D,h.c,h.d1,hx])
  exact ⟨t B.c (h.c.trans (by linarith only [h.pos])),t B.d1 h.d1⟩

set_option maxHeartbeats 800000 in
theorem pairs (i j : Fin 5) : Pair D (1200*ε) (B.H i) (B.H j) := by
  have hp := h.pos
  have hr := h.r
  have hi : disp B.r⁻¹ D ≤ ε := by rw [disp_inv]; exact hr
  have cb : Pair D (202*ε) B.c B.b :=
    h.bc.swap.mono (by linarith only [disp_ck B.b B.c D,h.b,h.c])
  have da := h.ca.rotate h.d1 h.ra_fix.near
    ((ad_disp _ _ _).trans (show _ ≤ 3*ε by linarith only [hr,h.a]))
  have db := cb.rotate h.d1 h.rb_fix.near
    ((ad_disp _ _ _).trans (show _ ≤ 5*ε by linarith only [hr,h.b]))
  have ea := h.ca.rotate h.e h.ra_back.near
    ((ad_disp _ _ _).trans (show _ ≤ 3*ε by linarith only [hi,h.a]))
  have eb := cb.rotate h.e h.rb_back.near
    ((ad_disp _ _ _).trans (show _ ≤ 5*ε by linarith only [hi,h.b]))
  have cd := h.cd_pair
  have de := cd.rotate h.d1 h.turn_d.near
    ((ad_disp _ _ _).trans (show _ ≤ 9*ε by linarith only [hr,h.d1]))
  have ce : WeightedNear D 0 (ad B.r⁻¹ B.d1) B.c := by
    rw [Base.d1,ad_cancel']; exact .refl _ _
  have ec := cd.rotate h.e ce (by rw [Base.d1,ad_cancel']; exact h.c : disp _ D ≤ 5*ε)
  have both (a b : Fin 5) {t : ℝ} (p : Pair D t (B.H a) (B.H b))
      (u : t ≤ 1144*ε) : Pair D (1200*ε) (B.H a) (B.H b) ∧
      Pair D (1200*ε) (B.H b) (B.H a) :=
    ⟨p.mono (by linarith),p.swap.mono (by
      linarith only [u,disp_ck (B.H a) (B.H b) D,h.moveH a,h.moveH b])⟩
  have ab : Pair D (168*ε) B.a B.b := ⟨h.na.near,h.nb.near⟩
  have a1 := both 0 1 ab (by linarith)
  have a2 := both 1 2 h.bc (by linarith)
  have a3 := both 2 0 h.ca (by linarith)
  have a4 := both 3 0 da (by linarith)
  have a5 := both 3 1 db (by linarith)
  have a6 := both 4 0 ea (by linarith)
  have a7 := both 4 1 eb (by linarith)
  have a8 := both 2 3 cd (by linarith)
  have a9 := both 3 4 de (by linarith)
  have a10 := both 4 2 ec (by linarith)
  have dd (x : UnitaryMatrix d) := (Pair.diag D x).mono (show 0 ≤ 1200*ε by linarith)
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

#print axioms pairs
end Raw
end MIPStar.Connes.Accel
