import Connes.Weighted.Propagate
import Deprecated.Connes.Weighted.Rotation

/-! Declarations formerly in `Connes.Weighted.Propagate` that no main theorem uses. -/

/-! One-sided propagation at the five suffixes. The constants match
the pointwise heat argument in CrownRelative. See CrownPropagate for
the corresponding argument from global relator bounds. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown ConnesSeven

variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

theorem Tested.compared (h : Tested B X e) (hx : IsSelfAdjoint X) (i : Fin 5) :
    Compared B (act (suffix B i) X) e := by
  intro j
  apply compare_disp
  rw [← act_mul, ← act_mul]
  exact (h.propagate (i,j)).action hx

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
