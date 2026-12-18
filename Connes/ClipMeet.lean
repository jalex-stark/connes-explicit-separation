module

public import Connes.ClipHalf
public import Connes.ClipTurn

@[expose] public section
/-! CLIP §2. A ternary split reports a second binary sign when
the first test succeeds. On the other branch the sign is unknown. -/
namespace MIPStar.Connes.Clip

open ThomGame.Analysis Matrix Square Trit
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {P Q : M d} {A B : M k}

/-- Mirror and two conditional errors on one branch. -/
structure Meet (T : Rect d k) (P : Obs d) (A B : M k) (δ : ℝ) : Prop where
  key : Square.Close (3*δ) (active P*T) (T*A)
  on : size (face P 0*T*(1-B)) ≤ δ
  off : size (face P 1*T*B) ≤ δ

theorem meet_slot {p : Obs d} (h : Meet T p A B δ) (v : IsStarProjection B) :
    Square.Close (5*δ) (face p 0*T) (T*A*B) := by
  have u := (Wire.skip h.on).symm.add (Wire.at_zero h.off).symm
  rw [add_zero,← Matrix.add_mul,← Matrix.add_mul] at u
  exact (u.trans (h.key.rproj v)).mono (by linarith)

theorem small_corner {p : Obs d} (h : Meet T p A B δ) (u : IsStarProjection A)
    (v : IsStarProjection B) : size (T*A*B*(1-A)) ≤ 8*δ := by
  have k := (compl h.key).lproj (face_proj p 0)
  rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,keep_first,sub_self,
    Matrix.zero_mul,← Matrix.mul_assoc] at k
  apply Wire.of_zero
  exact (((meet_slot h v).symm.rproj u.one_sub).trans k.symm).mono (by linarith)

/-- State commutator, including all four orientations of the two questions. -/
def Near (T : Rect d k) (A B : M k) (δ : ℝ) :=
  Square.Close (108*δ) (T*A*B) (T*B*A)

theorem near_of_meet {p : Obs d} (h : Meet T p A B δ) (u : IsStarProjection A)
    (v : IsStarProjection B) (q : IsStarProjection Q)
    (g : Square.Close (40*δ) (Q*T) (T*B)) : Near T A B δ := by
  have i := small_corner h u v
  have j := turn (active_proj p) q u v h.key g i
  rw [Near,Square.Close,show T*A*B-T*B*A = T*A*B*(1-A)-T*(1-A)*B*A by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.sub_mul]
    abel]
  exact (size_sub_le _ _).trans ((add_le_add i j).trans (by linarith))

theorem Near.flip (h : Near T A B δ) : Near T B A δ := Square.Close.symm h

theorem Near.other (h : Near T A B δ) : Near T (1-A) B δ := by
  rw [Near,Square.Close,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_one,sub_sub_sub_cancel_left]
  exact h.flip

theorem Near.swap (h : Near T A B δ) : Near T A (1-B) δ := h.flip.other.flip

/-- Over complementary selectors the two left slots give a full
Hermitian mirror, and hence a projection mirror. -/
theorem joint {p q : Obs d} (h : Meet T p A B δ) (g : Meet T q (1-A) B δ)
    (v : IsStarProjection B) :
    ∃ P : M d, IsStarProjection P ∧ Square.Close (40*δ) (P*T) (T*B) := by
  have e := (meet_slot h v).add (meet_slot g v)
  rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one] at e
  have t := ((face_proj p 0).isSelfAdjoint.add (face_proj q 0).isSelfAdjoint).isHermitian
  exact ⟨_,matrixHalfProjection_isStarProjection _,(round_mirror t v e).mono (by linarith)⟩

#print axioms meet_slot
#print axioms near_of_meet
#print axioms joint

end
end MIPStar.Connes.Clip
