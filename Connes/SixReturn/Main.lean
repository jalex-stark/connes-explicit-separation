import Connes.CrownFinish
import Connes.Move.Pad
import Connes.Spin
import Connes.Weighted.Interface
import Connes.SixPush

/-! The six independent unitaries, with a separate coarse tolerance for z.
No negative relation is transported to the padded coordinates. -/
namespace MIPStar.Connes.SixReturn

open Crown AltPort ConnesSeven Weighted
noncomputable section

variable {d : ℕ} {δ η : ℝ} {B : Six d}

/-- The four coarse centralities imply a displacement bound at all five lamps. -/
theorem central (g : B.Unsigned δ η) : B.Small B.z.val (3*η) := by
  have h (x : UnitaryMatrix d) (v : Near η (ck B.z x) 1) : disp x B.z.val ≤ η := by
    rw [disp_eq]
    exact (Near.ck_one.mp v).symm
  have f (x : UnitaryMatrix d) (v : disp x B.z.val ≤ η) :
      disp (ad x B.c) B.z.val ≤ 3*η := by
    rw [ad]
    apply (disp_mul _ _ _).trans
    rw [disp_inv]
    linarith only [disp_mul x B.c B.z.val,v,h _ g.zc]
  have q := g.za.pos
  intro i
  fin_cases i
  · exact (h _ g.za).trans (by linarith)
  · exact (h _ g.zb).trans (by linarith)
  · exact (h _ g.zc).trans (by linarith)
  · exact f _ (h _ g.zr)
  · exact f B.r⁻¹ (by rw [disp_inv]; exact h _ g.zr)

variable [NeZero d]

variable {A D : StarSubalgebra ℂ (CMatrix (Move.size d))}

#print axioms central

end
end MIPStar.Connes.SixReturn
