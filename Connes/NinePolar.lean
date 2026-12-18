module

public import Connes.SquareRect
public import LeanMipstar.QInfo.TraceNorm

@[expose] public section
/-! NINE §2. Polar rounding on a specified rectangular state. The
error is linear in the state-dependent Gram defect, including at
singular matrices. -/
namespace MIPStar.Connes.Nine
open Square Matrix ThomGame.Analysis
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {d k : ℕ} {a : ℝ}

theorem positive_add {D : M d} (hd : D.PosSemidef) (Y : Rect d k) :
    size Y ≤ size (D*Y+Y) := by
  have s := (Complex.nonneg_iff.mp (hd.conjTranspose_mul_mul_same Y).trace_nonneg).1
  have t := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (D*Y)).trace_nonneg).1
  rw [size,size,rectHSNorm_eq_sqrt_gram,rectHSNorm_eq_sqrt_gram]
  apply Real.sqrt_le_sqrt
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,Complex.add_re,
    Nat.cast_one,div_one]
  simp only [conjTranspose_mul,hd.1.eq,Matrix.mul_assoc] at s t ⊢
  linarith

theorem round_left (S : Rect d k) (A : M d) (h : Close a (Aᴴ*A*S) S) :
    ∃ u : U d, Close a (u.val*S) (A*S) := by
  obtain ⟨V,hv,g⟩ := QInfo.exists_unitary_mul_abs A
  let u : U d := ⟨V,hv⟩
  let D := CFC.abs A
  have hd : D.PosSemidef := CFC.sqrt_nonneg _ |>.posSemidef
  have t : D*D = Aᴴ*A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have w := positive_add hd (D*S-S)
  rw [Matrix.mul_sub,← Matrix.mul_assoc,t,sub_add_sub_cancel] at w
  refine ⟨u,Close.symm ?_⟩
  have e : A = u.val * D := g
  rw [Close,e,Matrix.mul_assoc,← Matrix.mul_sub,size,rectHSNorm_unitary_mul]
  exact w.trans h

theorem round_right (S : Rect d k) (A : M k) (h : Close a (S*A*Aᴴ) S) :
    ∃ u : U k, Close a (S*u.val) (S*A) := by
  have g : Close a (Aᴴᴴ*Aᴴ*Sᴴ) Sᴴ := by
    rw [Close,size,← rectHSNorm_conjTranspose]
    simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc]
    exact h
  obtain ⟨u,w⟩ := round_left _ _ g
  refine ⟨u⁻¹,?_⟩
  change Close a (S*u.valᴴ) (S*A)
  rw [Close,size,← rectHSNorm_conjTranspose]
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose]
  exact w

#print axioms round_left
#print axioms round_right
end
end MIPStar.Connes.Nine
