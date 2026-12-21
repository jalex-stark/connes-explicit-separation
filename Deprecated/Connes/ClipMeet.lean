import Connes.ClipMeet
import Deprecated.Connes.WirePlay

/-! Declarations formerly in `Connes.ClipMeet` that no main theorem uses. -/

/-! CLIP §2. A ternary split reports a second binary sign when
the first test succeeds. On the other branch the sign is unknown. -/
namespace MIPStar.Connes.Clip

open AltPort Matrix Square Trit
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {P Q : M d} {A B : M k}

/-- Over complementary selectors the two left slots give a full
Hermitian mirror, and hence a projection mirror. -/
theorem joint {p q : Obs d} (h : Meet T p A B δ) (g : Meet T q (1-A) B δ)
    (v : IsStarProjection B) :
    ∃ P : M d, IsStarProjection P ∧ Square.Close (40*δ) (P*T) (T*B) := by
  have e := (meet_slot h v).add (meet_slot g v)
  rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one] at e
  have t := ((face_proj p 0).isSelfAdjoint.add (face_proj q 0).isSelfAdjoint).isHermitian
  exact ⟨_,matrixHalfProjection_isStarProjection _,(round_mirror t v e).mono (by linarith)⟩

end
end MIPStar.Connes.Clip
