import Connes.GapFormal.Penalty
import Connes.GapFormal.Remainder

/-! Dinur/paper/costexpose.tex, lem:exposed. The diagonal factors of the
weighted square completion in an eigenbasis of the fresh effect. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Penalty
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Op ι} (hx : 0 ≤ X)
  (c : Penalty) {p : ℝ}

/-- s in the eigenbasis of X (lem:exposed). -/
def shrink (p : ℝ) : Op ι := p • res hx p

/-- The PSD diagonal with entries s(a-bs) (lem:exposed). -/
def weight (p : ℝ) : Op ι :=
  c.a • shrink hx p - c.b • (shrink hx p * shrink hx p)

/-- The multiplier of the test matrix in the dual square (lem:exposed). -/
def offset (p : ℝ) : Op ι :=
  act hx fun i => (eig hx i * rat p (eig hx i))/(c.a-c.b*part p (eig hx i))

/-- Spectral price operator at one quadrature node (lem:exposed). -/
def nodePrice (p : ℝ) : Op ι := act hx fun i => c.entry p (eig hx i)

/-- Diagonalize the shrinkage operator in the original eigenbasis (lem:exposed). -/
lemma shrink_act (p : ℝ) : shrink hx p = act hx fun i => part p (eig hx i) := by
  rw [shrink,res,← map_smul]
  rfl

/-- The shrinkage operator is self-adjoint (lem:exposed). -/
lemma shrink_star (p : ℝ) : (shrink hx p)ᴴ = shrink hx p := by
  rw [shrink_act,act_hermitian]

/-- Every shrinkage eigenvalue is between zero and one (lem:exposed). -/
lemma part_bounds (hp : p ∈ Set.Ioc (0:ℝ) 1) (i : ι) :
    part p (eig hx i) ∈ Set.Icc (0:ℝ) 1 := by
  have h := eig_nonneg hx i
  have he := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp.2) h) hp.1
  exact ⟨mul_nonneg hp.1.le (inv_nonneg.mpr he.le),part_le h ⟨hp.1.le,hp.2⟩ he⟩

/-- Compute the spectral weight used in the square completion (lem:exposed). -/
lemma weight_act (p : ℝ) : weight hx c p =
    act hx fun i => part p (eig hx i) * (c.a - c.b * part p (eig hx i)) := by
  rw [weight,shrink_act,← map_mul,← map_smul,← map_smul,← map_sub]
  apply congrArg (act hx)
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

/-- The weight in the completed square is self-adjoint (lem:exposed). -/
lemma weight_star (p : ℝ) : (weight hx c p)ᴴ = weight hx c p := by
  rw [weight_act,act_hermitian]

/-- The weight in the completed square is positive semidefinite (lem:exposed). -/
lemma weight_pos (hp : p ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ weight hx c p := by
  rw [weight_act,← map_zero (act hx)]
  apply act_mono
  intro i
  have e := part_bounds hx hp i
  exact mul_nonneg e.1 (c.positive _ e.2).le

/-- The offset gives exactly the cross term against the shrunken block (lem:exposed). -/
lemma offset_cross (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    (offset hx c p)ᴴ * weight hx c p = (block hx p)ᴴ * shrink hx p := by
  rw [offset,act_hermitian,weight_act,block_star,block_act,shrink_act,← map_mul,← map_mul]
  apply congrArg (act hx)
  funext i
  simp only [Pi.mul_apply]
  have hn := (c.positive _ (part_bounds hx hp i).2).ne'
  field_simp

/-- The weighted square of the offset equals the node price (lem:exposed). -/
lemma offset_price (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    (offset hx c p)ᴴ * weight hx c p * offset hx c p = nodePrice hx c p := by
  rw [offset_cross hx c hp,block_star,block_act,shrink_act,offset,nodePrice,
    ← map_mul,← map_mul]
  apply congrArg (act hx)
  funext i
  simp only [Pi.mul_apply,entry,value,div_eq_mul_inv]
  ring

#print axioms weight_pos
#print axioms offset_cross
#print axioms offset_price
end MIPStar.GapFormal.Image
