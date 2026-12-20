import Connes.GapFormal.OrdinaryEvent

/-! Dinur/paper/costbatch.tex and costweighted.tex, eq:finalbatch. Trace on the reduced density
is the unnormalized form of the local operator. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

open HS Decoder
/-- Unnormalized reduced density on the first tensor factor (eq:finalbatch). -/
def density := rect v*(rect v)ᴴ

omit [DecidableEq ι] [DecidableEq κ] in
/-- The reduced density is positive (eq:finalbatch). -/
lemma density_pos : 0 ≤ density v := gram_star_nn _

/-- Evaluate a left local operator using the reduced density (eq:finalbatch). -/
lemma left_form (X : Op ι) :
    ip v ((AL).op X *ᵥ v) = tr (X*density v) := by
  change ip (flat (rect v)) (flat (rect ((X ⊗ₖ (1:Op κ)) *ᵥ v))) = _
  rw [flat_dot,dot,rect_mul,transpose_one,Matrix.mul_one,rotate,density,Matrix.mul_assoc]

/-- Evaluate a right local operator using the reversed vector (eq:finalbatch). -/
lemma right_form (Y : Op κ) :
    ip v ((BR).op Y *ᵥ v) = tr (Y*density (reverse v)) := by
  change ip (flat (rect v)) (flat (rect (((1:Op ι) ⊗ₖ Y) *ᵥ v))) =
    tr (Y*((rect v)ᵀ * (rect v)ᴴᵀ))
  rw [flat_dot,dot,rect_mul,Matrix.one_mul,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,← Matrix.transpose_transpose Y,
    ← Matrix.transpose_mul,Matrix.transpose_transpose,HS.tr,HS.tr,trace_transpose]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Trace of the reduced density is the squared norm (eq:finalbatch). -/
lemma mass : tr (density v) = N₂ v := by
  rw [density,rotate]
  exact rect_sq v

#print axioms density_pos
#print axioms left_form
#print axioms right_form
end Channel
end MIPStar.GapFormal.ScalePrice
