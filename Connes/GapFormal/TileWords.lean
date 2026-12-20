import Connes.GapFormal.TileFourier

/-! costfree.tex. The measured seed projectors and their Walsh transforms. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

open BridgeWalsh (ip ip_self ip_sym ip_sum_r ip_smul_l ip_smul_r)
open BridgeHybrid (group part)
local notation "N₂" => BridgeJoin.sq

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [DecidableEq V]
variable (P : Pairing F V)
omit [Fintype F]

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Distribute a left finite sum over a tensor product (sec:freegame). -/
lemma kron_left {I : Type} [Fintype I] (f : I → Op ι) (x : Op κ) :
    (∑ i, f i) ⊗ₖ x = ∑ i, f i ⊗ₖ x := by
  ext
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Distribute a right finite sum over a tensor product (sec:freegame). -/
lemma kron_right {I : Type} [Fintype I] (x : Op ι) (f : I → Op κ) :
    x ⊗ₖ (∑ i, f i) = ∑ i, x ⊗ₖ f i := by
  ext
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

/-- Signed observable obtained by applying a parity to the measured answer (sec:freegame). -/
def phaseOp (M : Projectors A ι) (f : A → V) (x : V) :=
  obs M (fun a => P.twist.bit (f a) x)

/-- Regroup the observable by its vector readout (sec:freegame). -/
lemma grouped (M : Projectors A ι) (f : A → V) (x : V) :
    phaseOp P M f x = ∑ i, sgn (P.twist.bit i x) • (group M f).E i := by
  simp only [phaseOp,obs,group,BridgeHybrid.part,Finset.smul_sum,smul_ite,smul_zero]
  rw [sum_comm (s:=univ (α:=V))]
  simp only [sum_ite_eq,mem_univ,ite_true]

variable (v : ι × κ → ℂ)

/-- Identify left action with the Walsh transform of the projected vectors (sec:freegame). -/
lemma on_left (M : Projectors A ι) (f : A → V) (x : V) :
    (phaseOp P M f x ⊗ₖ (1 : Op κ)) *ᵥ v =
      walsh P (fun i => ((group M f).E i ⊗ₖ (1 : Op κ)) *ᵥ v) x := by
  simp only [walsh,grouped,kron_left,smul_kronecker,sum_mulVec,Matrix.smul_mulVec]

/-- Identify right action with the Walsh transform of the projected vectors (sec:freegame). -/
lemma on_right (M : Projectors B κ) (f : B → V) (x : V) :
    ((1 : Op ι) ⊗ₖ phaseOp P M f x) *ᵥ v =
      walsh P (fun i => ((1 : Op ι) ⊗ₖ (group M f).E i) *ᵥ v) x := by
  simp only [walsh,grouped,kron_right,kronecker_smul,sum_mulVec,Matrix.smul_mulVec]

#print axioms grouped
#print axioms on_left
#print axioms on_right
end MIPStar.GapFormal.ScalePrice.Tile
