module

public import Connes.Weighted.Rotation

@[expose] public section
/-! One-sided propagation at the five suffixes. The constants match
the pointwise heat argument in CrownRelative. See CrownPropagate for
the corresponding argument from global relator bounds. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown ConnesSeven

variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

def Compared (B : Base d) (X : CMatrix d) (e : ℝ) : Prop :=
  ∀ i, disp (comparison B i).1 X ≤ disp (comparison B i).2 X + 2*e

theorem Tested.compared (h : Tested B X e) (hx : IsSelfAdjoint X) (i : Fin 5) :
    Compared B (act (suffix B i) X) e := by
  intro j
  apply compare_disp
  rw [← act_mul, ← act_mul]
  exact (h.propagate (i,j)).action hx

theorem Compared.rotate (g : Compared B X e) (h : B.Small X s) (he : 0 ≤ e) :
    B.Small (act B.r⁻¹ X) (s+2*e) := by
  intro j
  rw [disp_ad]
  fin_cases j
  · exact (g 0).trans (add_le_add_left (h 0) _)
  · exact (g 1).trans (add_le_add_left (h 1) _)
  · exact (h 3).trans (le_add_of_nonneg_right (by positivity))
  · exact (g 2).trans (add_le_add_left (h 4) _)
  · change disp (ad B.r (ad B.r⁻¹ B.c)) X ≤ _
    rw [ad_cancel]
    exact (h 2).trans (le_add_of_nonneg_right (by positivity))

theorem Compared.back (g : Compared B X e) (h : B.Small X s) (he : 0 ≤ e) :
    B.Small (act B.r X) (s+2*e) := by
  intro j
  rw [← inv_inv B.r, disp_ad]
  fin_cases j
  · exact (g 3).trans (add_le_add_left (h 0) _)
  · exact (g 4).trans (add_le_add_left (h 1) _)
  · exact (h 4).trans (le_add_of_nonneg_right (by positivity))
  · change disp (ad B.r⁻¹ (ad B.r B.c)) X ≤ _
    rw [ad_cancel']
    exact (h 2).trans (le_add_of_nonneg_right (by positivity))
  · exact (g 5).trans (add_le_add_left (h 3) _)

theorem Compared.shear (g : Compared B X e) (h : B.Small X s) :
    B.Small (act B.t⁻¹ X) (16*s+2*e) := by
  have k (i : Fin 5) : disp (B.H i) X ≤ 16*s :=
    (h i).trans (by linarith only [h.pos])
  intro j
  rw [disp_ad]
  fin_cases j
  · exact (g 6).trans (add_le_add_left (k 0) _)
  · exact (g 7).trans (add_le_add_left (k 1) _)
  · exact (g 8).trans (add_le_add_left (k 2) _)
  · apply (g 10).trans
    apply add_le_add_left
    change disp (ck (ck B.c B.a) (ck B.b B.d1)) X ≤ _
    have l : disp (ck B.c B.a) X ≤ 4*s := by
      have a : disp B.c X ≤ s := h 2
      have b : disp B.a X ≤ s := h 0
      linarith only [disp_ck B.c B.a X,a,b]
    have m : disp (ck B.b B.d1) X ≤ 4*s := by
      have a : disp B.b X ≤ s := h 1
      have b : disp B.d1 X ≤ s := h 3
      linarith only [disp_ck B.b B.d1 X,a,b]
    linarith only [disp_ck (ck B.c B.a) (ck B.b B.d1) X,l,m]
  · exact (g 9).trans (add_le_add_left (k 4) _)

theorem Tested.inverse_small (h : Tested B X e) (hx : IsSelfAdjoint X)
    (he : 0 ≤ e) (hs : e ≤ s) (a : B.Small X (20*s)) (i : Fin 9) :
    B.Small (act (B.G i)⁻¹ X) (512*s) := by
  have i0 : Compared B X e := by
    have l : act (1 : UnitaryMatrix d) X = X := by
      change (1 : CMatrix d)*X*star (1 : CMatrix d) = X
      simp
    have m : Compared B (act 1 X) e := h.compared hx 0
    rwa [l] at m
  have i1 : Compared B (act B.r⁻¹ X) e := h.compared hx 1
  have i2 : Compared B (act B.r X) e := h.compared hx 2
  have i3 : Compared B (act B.t⁻¹ (act B.r⁻¹ X)) e := by
    rw [← act_mul]; exact h.compared hx 3
  have i4 : Compared B (act B.t⁻¹ (act B.r X)) e := by
    rw [← act_mul]; exact h.compared hx 4
  fin_cases i
  · exact (a.inside 0).mono (by linarith only [he,hs])
  · exact (a.inside 1).mono (by linarith only [he,hs])
  · exact (a.inside 2).mono (by linarith only [he,hs])
  · exact (a.inside 3).mono (by linarith only [he,hs])
  · exact (a.inside 4).mono (by linarith only [he,hs])
  · exact (i0.rotate a he).mono (by linarith only [he,hs])
  · exact (i0.shear a).mono (by linarith only [he,hs])
  · change B.Small (act (ad B.r B.t)⁻¹ X) _
    rw [ad, mul_inv_rev, inv_inv, mul_inv_rev, act_mul, act_mul]
    exact (i3.back (i1.shear (i0.rotate a he)) he).mono (by linarith only [he,hs])
  · change B.Small (act (ad B.r⁻¹ B.t)⁻¹ X) _
    rw [ad, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, act_mul, act_mul]
    exact (i4.rotate (i2.shear (i0.back a he)) he).mono (by linarith only [he,hs])

#print axioms Tested.inverse_small
end MIPStar.Connes.Weighted
