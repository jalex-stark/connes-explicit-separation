import Connes.GapFormal.FrameCost

/-! Dinur/paper/costcoherent.tex, conversion from actual tensor readouts
to rectangular matrices. The prefix player acts on the right by transpose. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open ScalePrice
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq ι] [DecidableEq κ]
  (P : Projectors A ι) (Q : Projectors A κ)

/-- Transpose each effect to place it on the right of the coefficient matrix (sec:coherent). -/
def flipped : Projectors A ι where
  E a := (P.E a)ᵀ
  pos a := (P.pos a).posSemidef.transpose.nonneg
  sum := by rw [← Matrix.transpose_sum,P.sum,transpose_one]
  proj a := by rw [← Matrix.transpose_mul,P.proj]

/-- Transposing the effects commutes with grouping their labels (sec:coherent). -/
theorem flipped_coarse [DecidableEq B] (a : A → B) :
    flipped (coarse P a) = coarse (flipped P) a := by
  suffices he : (flipped (coarse P a)).E = (coarse (flipped P) a).E by
    generalize flipped (coarse P a) = X at *
    generalize coarse (flipped P) a = Y at *
    cases X
    cases Y
    simp only [Projectors.mk.injEq]
    exact he
  funext b
  simp only [flipped,coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.transpose_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- Transposition preserves the Hilbert–Schmidt norm (sec:coherent). -/
theorem transpose_sq (Y : Matrix ι κ ℂ) : sqF Yᵀ = sqF Y := by
  change tr (Yᴴᵀ*Yᵀ) = tr (Yᴴ*Y)
  rw [← Matrix.transpose_mul,rotate Yᴴ,tr,Matrix.trace_transpose]
  rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Reshaping preserves vector differences (sec:coherent). -/
lemma rect_sub (u v : ι × κ → ℂ) : rect (u-v) = rect u-rect v := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Express a tensor action as two-sided matrix multiplication (sec:coherent). -/
lemma rect_mul (A : Op ι) (B : Op κ) (u : ι × κ → ℂ) :
    rect ((A ⊗ₖ B) *ᵥ u) = A*rect u*Bᵀ :=
  congrArg rect (flat_mul (rect u) A B)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Reshape a sum by summing coefficient matrices (sec:coherent). -/
lemma rect_sum (x : A → ι × κ → ℂ) : rect (∑ a, x a) = ∑ a, rect (x a) := by
  ext i j
  simp only [rect,of_apply,Matrix.sum_apply,Finset.sum_apply]

/-- Projection onto equality of the two readouts (sec:coherent). -/
def synchrony : Op (ι × κ) := ∑ a, P.E a ⊗ₖ Q.E a

/-- With Alice on the left, agreement is matrix alignment with transposed right effects
(sec:coherent). -/
theorem apply_left (u : ι × κ → ℂ) :
    rect (synchrony P Q *ᵥ u) = aligned P (flipped Q) (rect u) := by
  simp only [synchrony,sum_mulVec,rect_sum,rect_mul,aligned,flipped]

/-- With Bob on the left, agreement is alignment of the transposed state (sec:coherent). -/
theorem apply_right (u : ι × κ → ℂ) :
    (rect (synchrony P Q *ᵥ u))ᵀ = aligned Q (flipped P) (rect u)ᵀ := by
  simp only [apply_left,aligned,flipped,Matrix.transpose_sum,Matrix.transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

#print axioms flipped_coarse
#print axioms transpose_sq
#print axioms apply_left
#print axioms apply_right
end MIPStar.GapFormal.HS
