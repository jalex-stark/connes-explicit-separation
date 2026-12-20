import Connes.GapFormal.HankelIndices
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Dinur/paper/costdirections.tex. A bordered matrix transfers the
rank-one perturbation to a single row. No nonsingularity premise is
needed, even at the constant part of the polynomial. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

namespace Block
open Matrix Polynomial
open scoped Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every affine function has degree at most one (sec:directions). -/
lemma affine (a b : F) : Degree 1 (fun t => a + t*b) := by
  have h : Degree 1 (fun t : F => t) := ⟨X,by simp,fun _ => eval_X⟩
  exact (Degree.const 1 a).add (h.mul (Degree.const 0 b))

/-- The determinant under a rank-one perturbation is affine even at a singular matrix
(sec:directions). -/
theorem rank_one (A : Matrix I I F) (u v : I → F) :
    Degree 1 (fun t => (A+t • vecMulVec u v).det) := by
  let U := replicateCol Unit u
  let V := replicateRow Unit v
  let B := fromBlocks A U (0 : Matrix Unit I F) (1 : Matrix Unit Unit F)
  let w : I ⊕ Unit → F := Sum.elim (fun i => -v i) (fun _ => 0)
  let k : I ⊕ Unit := .inr ()
  have e (t : F) : B.updateRow k (B k+t • w) = fromBlocks A U ((-t) • V) 1 := by
    ext i j
    cases i <;> cases j <;> simp [B,k,updateRow_apply,w,V]
  have q (t : F) : (A+t • vecMulVec u v).det = B.det+t*(B.updateRow k w).det := by
    have m : U * ((-t) • V) = -(t • vecMulVec u v) := by
      ext i j
      simp [U,V,mul_apply,vecMulVec]
      ring
    have z := congrArg det (e t)
    rw [det_fromBlocks_one₂₂,m,sub_neg_eq_add,det_updateRow_add,updateRow_eq_self,
      det_updateRow_smul] at z
    exact z.symm
  simp only [q]
  exact affine ..

end Block
#print axioms Block.rank_one
end MIPStar.GapFormal.ScalePrice.Codes
