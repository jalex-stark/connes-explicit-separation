import Connes.GapFormal.BothPrice

/-! Dinur/paper/costweighted.tex eq:finalbatch. A local finite
matrix algebra acting as one tensor factor of the players' space. -/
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

/-- Positive real algebra action of local matrices on the joint system (eq:finalbatch). -/
structure Actor (ι τ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] where
  op : Op ι →ₐ[ℝ] Op τ
  positive : ∀ {X}, 0 ≤ X → 0 ≤ op X

namespace Actor

/-- Act on the left tensor factor (eq:finalbatch). -/
def left (κ : Type) [Fintype κ] [DecidableEq κ] : Actor ι (ι × κ) where
  op := {
    toFun := fun X => X ⊗ₖ (1 : Op κ)
    map_one' := one_kronecker_one
    map_zero' := zero_kronecker _
    map_add' := fun X Y => add_kronecker X Y _
    map_mul' := fun X Y => by rw [← mul_kronecker_mul,Matrix.one_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        smul_kronecker,one_kronecker_one] }
  positive h := (h.posSemidef.kronecker PosSemidef.one).nonneg

/-- Act on the right tensor factor (eq:finalbatch). -/
def right (ι : Type) [Fintype ι] [DecidableEq ι] : Actor κ (ι × κ) where
  op := {
    toFun := fun X => (1 : Op ι) ⊗ₖ X
    map_one' := one_kronecker_one
    map_zero' := kronecker_zero _
    map_add' := fun X Y => kronecker_add _ X Y
    map_mul' := fun X Y => by rw [← mul_kronecker_mul,Matrix.one_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        kronecker_smul,one_kronecker_one] }
  positive h := (PosSemidef.one.kronecker h.posSemidef).nonneg

variable (l : Actor ι τ) (r : Actor κ τ)
/-- Require the images of two actions to commute (eq:finalbatch). -/
def Opposite := ∀ X Y, Commute (l.op X) (r.op Y)

/-- The two tensor factor actions commute (eq:finalbatch). -/
theorem apart : Opposite (left (ι:=ι) κ) (right (κ:=κ) ι) := by
  intro X Y
  change (X ⊗ₖ (1 : Op κ))*((1 : Op ι) ⊗ₖ Y) = ((1 : Op ι) ⊗ₖ Y)*(X ⊗ₖ (1 : Op κ))
  simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Commutation of two actions is symmetric (eq:finalbatch). -/
lemma opp (h : Opposite l r) : Opposite r l := fun X Y => (h Y X).symm

/-- Transport a projective measurement through the action (eq:finalbatch). -/
def pvm (P : Projectors A ι) : Projectors A τ where
  E a := l.op (P.E a)
  pos a := l.positive (P.pos a)
  sum := by rw [← map_sum,P.sum,map_one]
  proj a := by rw [← map_mul,P.proj]

/-- Transport the entire family of line measurements (eq:finalbatch). -/
def reader (S : Scan F ι) : Scan F τ where
  lines := S.lines
  P z w := l.pvm (S.P z w)

/-- The action commutes with finite matrix averages (eq:finalbatch). -/
lemma mix_op (p : Draw A) (X : A → Op ι) :
    mix p.w (fun a => l.op (X a)) = l.op (mix p.w X) := by
  simp only [mix,map_sum,map_smul]

#print axioms left
#print axioms right
#print axioms apart
#print axioms pvm
end Actor
end Channel
end MIPStar.GapFormal.ScalePrice
