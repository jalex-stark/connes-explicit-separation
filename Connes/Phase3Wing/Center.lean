import Connes.Phase3Wing.Bisect

/-! Average the estimators formed from the two outcomes. The common
completeness error survives with coefficient one half, since its
right-hand multiplier is the binary reflection. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Square AltPort Matrix Trit Clip Prism
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k : ℕ} {T : Rect d k} {A C F G H J : M d} {B : M k} {a δ ε : ℝ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def center (A C : M d) : M d := (1/2:ℝ) • (1+A-C)

theorem herm (u : IsHermitian A) (v : IsHermitian C) : IsHermitian (center A C) := by
  rw [IsHermitian,center,conjTranspose_smul,star_trivial,conjTranspose_sub,conjTranspose_add,
    conjTranspose_one,u.eq,v.eq]

theorem center_add (A C : M d) : center A C + center A C = 1+A-C := by
  rw [center,← add_smul,show (1:ℝ)/2+1/2 = 1 by norm_num,one_smul]

theorem center_bound (b : IsStarProjection B) (h : Square.Close a ((A+C)*T) T)
    (x : size (A*T*(1-B)) ≤ ε) (y : size (C*T*B) ≤ ε) :
    Square.Close ((a+4*ε)/2) (center A C*T) (T*B) := by
  have j := h.R (Cross.sign b)
  have e := j.add (Cross.factor (Cross.reverse (Wire.at_zero x) (Wire.at_zero y)))
  apply Cross.doubled (a:=a+2*(ε+ε)) _ (by linarith)
  rw [Square.Close] at e ⊢
  rw [← Matrix.add_mul,center_add]
  convert e using 2
  simp only [Cross.sign_R,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  abel

theorem activate (p : Port T B F G δ) (r : Port T B H J δ) (n : 0 ≤ δ)
    (b : IsStarProjection B) (z : Square.Close ε (weight (F+G+(H+J))*T) T) :
    Copy T B (181*δ+ε/40) := by
  have h := herm (weight_herm (p.pos.isSelfAdjoint.add r.pos.isSelfAdjoint).isHermitian)
    (weight_herm (p.neg.isSelfAdjoint.add r.neg.isSelfAdjoint).isHermitian)
  have u := p.on
  have v := r.on
  have u' := p.off
  have v' := r.off
  simp only [Matrix.mul_assoc] at u v u' v'
  have x := stripped u v p.pos r.pos
  have y := stripped u' v' p.neg r.neg
  rw [← Matrix.mul_assoc] at x y
  have m := center_bound b (left_total p r n b z) x y
  exact ⟨_,matrixHalfProjection_isStarProjection _,(bisect h b m).mono (by linarith)⟩

#print axioms center_bound
#print axioms activate
end
end MIPStar.Connes.Phase3Wing.Balance
