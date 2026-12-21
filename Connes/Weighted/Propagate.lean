import Connes.Weighted.Rotation

/-! One-sided propagation at the five suffixes. The constants match
the pointwise heat argument in CrownRelative. See CrownPropagate for
the corresponding argument from global relator bounds. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown ConnesSeven

variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

def Compared (B : Base d) (X : CMatrix d) (e : ℝ) : Prop :=
  ∀ i, disp (comparison B i).1 X ≤ disp (comparison B i).2 X + 2*e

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

end MIPStar.Connes.Weighted
