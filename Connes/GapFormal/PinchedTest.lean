import Connes.GapFormal.HashBlock
import Connes.GapFormal.DiagonalPart
import Connes.GapFormal.Simulate

/-! Dinur/paper/costshort.tex eq:merged. Leakage is evaluated on arbitrary
unnormalized vectors, including vectors conditioned on a remote outcome. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)

omit [DecidableEq ι] in
/-- The energy of an orthogonal projection is its quadratic form (eq:merged). -/
lemma energy {D : Op ι} (h : Orth D) : N₂ (D *ᵥ u) = ip u (D *ᵥ u) := by
  rw [← ip_self,ip_adj,h.star,mulVec_mulVec,h.sq]

/-- A complete projective measurement resolves the full vector norm (eq:merged). -/
lemma resolve : ∑ x, N₂ (P.E x *ᵥ u) = N₂ u := by
  simp only [energy u (HS.orth P _),← ip_sum_r,← sum_mulVec,P.sum,one_mulVec,ip_self]

/-- The squared norm after an effect is at most its quadratic form (eq:merged). -/
lemma effect {D : Op ι} (h : 0 ≤ D) (hu : D ≤ 1) :
    N₂ (D *ᵥ u) ≤ ip u (D *ᵥ u) := by
  have hm : Commute D (1-D) := (Commute.one_right D).sub_right (Commute.refl D)
  have he := hm.mul_nonneg h (sub_nonneg.mpr hu)
  rw [Matrix.mul_sub,Matrix.mul_one] at he
  have e := (Complex.nonneg_iff.mp (he.posSemidef.dotProduct_mulVec_nonneg u)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at e
  rw [← ip_self,ip_adj,h.posSemidef.isHermitian.eq,mulVec_mulVec]
  exact sub_nonneg.mp e

/-- A POVM's summed squared outputs cost at most the input energy (eq:merged). -/
lemma povm_cap : ∑ d, N₂ (M.E d *ᵥ u) ≤ N₂ u := by
  have h (d) : M.E d ≤ 1 := by
    rw [← M.sum_eq_one]
    exact single_le_sum (f:=M.E) (fun i _ => (M.posSemidef i).nonneg) (mem_univ d)
  refine (sum_le_sum fun d _ => effect u (M.posSemidef d).nonneg (h d)).trans_eq ?_
  rw [← ip_sum_r,← sum_mulVec,M.sum_eq_one,one_mulVec,ip_self]

/-- Pinching commutes with summing the effects (eq:merged). -/
lemma pinch_sum (R : B → Op ι) :
    ∑ d, HS.pinch P (R d) = HS.pinch P (∑ d, R d) := by
  simp only [HS.pinch,Matrix.mul_sum,Matrix.sum_mul]
  rw [sum_comm]

/-- Apply the same pinching to every effect of a POVM (eq:merged). -/
def pinched : POVM B ι where
  E d := HS.pinch P (M.E d)
  posSemidef d := (HS.pinch_pos P (M.posSemidef d).nonneg).posSemidef
  sum_eq_one := by rw [pinch_sum,M.sum_eq_one,HS.pinch_one]

/-- Quadratic form of L(P,M) in costshort.tex (eq:merged). -/
def leak := N₂ u - ∑ d, N₂ (HS.pinch P (M.E d) *ᵥ u)

/-- The pinched measurement has nonnegative energy loss (eq:merged). -/
theorem leak_nn : 0 ≤ leak P M u := sub_nonneg.mpr (povm_cap (pinched P M) u)

/-- The sum of the pinched outputs equals the original vector (eq:merged). -/
lemma total : ∑ d, (HS.pinch P (M.E d) *ᵥ u) = u := by
  rw [← sum_mulVec,pinch_sum,M.sum_eq_one,HS.pinch_one,one_mulVec]

#print axioms resolve
#print axioms povm_cap
#print axioms leak_nn
end Leakage
end MIPStar.GapFormal.ScalePrice
