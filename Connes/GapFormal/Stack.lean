import Connes.GapFormal.InspectionFees

/-! Dinur/paper/costdirect.tex eq:dualtest. A possibly incomplete
projective measurement on the joint space, indexed by the compared
summaries. The missing projection is failure. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Connes.Dinur.BridgePath

/-- An orthogonal projective submeasurement (eq:dualtest). -/
structure Stack (A ι : Type) [Fintype ι] where
  E : A → Op ι
  orth : ∀ a, Orth (E a)
  disjoint : ∀ a b, a ≠ b → E a * E b = 0

namespace Stack
variable {A B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype A]
  (H : Stack A ι) (K : Stack B κ)

/-- Total support of the labeled orthogonal effects (eq:dualtest). -/
def S := ∑ a, H.E a

/-- The total support fixes each component by left multiplication (eq:dualtest). -/
lemma one (a : A) : H.S * H.E a = H.E a := by
  rw [S,Matrix.sum_mul,sum_eq_single a,(H.orth a).sq]
  · exact fun b _ hb => H.disjoint b a hb
  · simp

/-- The total support fixes each component by right multiplication (eq:dualtest). -/
lemma one' (a : A) : H.E a * H.S = H.E a := by
  rw [S,Matrix.mul_sum,sum_eq_single a,(H.orth a).sq]
  · exact fun b _ hb => H.disjoint a b (Ne.symm hb)
  · simp

/-- The sum of pairwise orthogonal projections is a projection (eq:dualtest). -/
theorem total : Orth H.S where
  star := by simp only [S,conjTranspose_sum,(H.orth _).star]
  sq := by
    change H.S * (∑ a, H.E a) = _
    simp only [Matrix.mul_sum,H.one]
    rfl

/-- The sum of label energies is the energy in the total support (eq:dualtest). -/
lemma energy (v : ι → ℂ) :
    ∑ a, N₂ (H.E a *ᵥ v) = N₂ (H.S *ᵥ v) := by
  rw [H.total.energy,S,sum_mulVec,ip_sum_r]
  exact sum_congr rfl fun a _ => (H.orth a).energy v

/-- The sum of label energies is at most the full squared norm (eq:dualtest). -/
lemma contraction (v : ι → ℂ) : ∑ a, N₂ (H.E a *ᵥ v) ≤ N₂ v :=
  (H.energy v).trans_le (H.total.contract v)

variable [DecidableEq ι] [DecidableEq κ]

/-- View a complete projective measurement as a family of orthogonal effects (eq:dualtest). -/
def complete (P : Projectors A ι) : Stack A ι :=
  ⟨P.E,fun a => ⟨proj_star P a,P.proj a⟩,proj_orthogonal P⟩

/-- The support of a complete projective measurement is the identity (eq:dualtest). -/
lemma complete_S (P : Projectors A ι) : (complete P).S = 1 := P.sum

/-- Place all labeled effects on the left tensor factor (eq:dualtest). -/
def onLeft : Stack A (ι × κ) where
  E a := H.E a ⊗ₖ (1 : Op κ)
  orth a := (H.orth a).tensor Orth.identity
  disjoint a b h := by
    rw [← mul_kronecker_mul,H.disjoint a b h,zero_kronecker]

/-- Place all labeled effects on the right tensor factor (eq:dualtest). -/
def onRight : Stack B (ι × κ) where
  E b := (1 : Op ι) ⊗ₖ K.E b
  orth b := Orth.identity.tensor (K.orth b)
  disjoint a b h := by
    rw [← mul_kronecker_mul,K.disjoint a b h,kronecker_zero]

omit [DecidableEq ι] in
/-- The left lift tensors the total support with a right identity (eq:dualtest). -/
lemma left_S : (H.onLeft (κ:=κ)).S = H.S ⊗ₖ (1 : Op κ) := by
  ext x y
  simp only [S,onLeft,Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]

omit [DecidableEq κ] in
/-- The right lift tensors the total support with a left identity (eq:dualtest). -/
lemma right_S [Fintype B] : (K.onRight (ι:=ι)).S = (1 : Op ι) ⊗ₖ K.S := by
  ext x y
  simp only [S,onRight,Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

end Stack
#print axioms Stack.total
#print axioms Stack.contraction
#print axioms Stack.left_S
#print axioms Stack.right_S
end MIPStar.GapFormal.ScalePrice
