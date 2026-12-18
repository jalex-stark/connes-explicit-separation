module

public import Connes.Restack.Blocks
public import Connes.Restack.Change

@[expose] public section
/-! FINITE2 §5. Embed into the amplified action and compress back.
Both directions cost at most 2⁻¹⁶⁵ on square root energy, including the
change of tuple, uniformly on operator contractions. -/

namespace MIPStar.Connes.Restack

open ThomGame.Analysis Matrix Refine
open Twins (Full liftAction contract_product contract_adjoint hs_right hs_left energy_sandwich
  energy_adjoint)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ} {U : Fin h → UnitaryMatrix d} {C : OverlapCover U n}

set_option exponentiation.threshold 1024

noncomputable def embed (R : Pruned C m) (X : CMatrix m) : Full n d :=
  liftJ R * X * (liftJ R)ᴴ

noncomputable def compress (R : Pruned C m) (Z : Full n d) : CMatrix m :=
  (liftJ R)ᴴ * Z * liftJ R

theorem embed_contract (R : Pruned C m) {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    ‖embed R X‖ ≤ 1 :=
  contract_product (contract_product (liftJ_contract R) hx) (contract_adjoint (liftJ_contract R))

theorem compress_contract (R : Pruned C m) {Z : Full n d} (hz : ‖Z‖ ≤ 1) :
    matrixOpNorm (compress R Z) ≤ 1 :=
  contract_product (contract_product (contract_adjoint (liftJ_contract R)) hz) (liftJ_contract R)

theorem compress_embed (R : Pruned C m) (X : CMatrix m) :
    compress R (embed R X) = X := by
  unfold compress embed
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, liftJ_gram, Matrix.one_mul,
    Matrix.mul_assoc, liftJ_gram, Matrix.mul_one]

theorem compress_distance (R : Pruned C m) (X : CMatrix m) (Z : Full n d) :
    rectHSNorm d (X - compress R Z) ≤ rectHSNorm d (embed R X - Z) := by
  have he : X - compress R Z = (liftJ R)ᴴ * (embed R X - Z) * liftJ R := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    exact congrArg (· - compress R Z) (compress_embed R X).symm
  rw [he]
  exact (hs_right d _ (liftJ_contract R)).trans (hs_left d (contract_adjoint (liftJ_contract R)) _)

theorem liftJ_root (R : Pruned C m) :
    Real.sqrt (matrixIntertwiningEnergy d R.v (liftAction n U) (liftJ R)) ≤
      (1 / 2 : ℝ)^186 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, (liftJ_energy R).trans (by norm_num)⟩

theorem embed_root [NeZero h] (R : Pruned C m) {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) (embed R X)) ≤
      Real.sqrt (matrixIntertwiningEnergy d R.W R.W X) + (1 / 2 : ℝ)^165 := by
  have ht := energy_sandwich d R.v (liftAction n U) (liftJ_contract R)
    (show ‖X‖ ≤ 1 from hx)
  refine ht.trans ?_
  linarith only [liftJ_root R, (edit_transfer R X hx).1]

theorem compress_root [NeZero h] (R : Pruned C m) {Z : Full n d} (hz : ‖Z‖ ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy d R.W R.W (compress R Z)) ≤
      Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) Z) +
        (1 / 2 : ℝ)^165 := by
  have ht := energy_sandwich d (liftAction n U) R.v (contract_adjoint (liftJ_contract R)) hz
  rw [conjTranspose_conjTranspose, energy_adjoint] at ht
  refine (edit_transfer R (compress R Z) (compress_contract R hz)).2.trans ?_
  unfold compress
  linarith only [ht, liftJ_root R]

#print axioms compress_distance
#print axioms embed_root
#print axioms compress_root

end MIPStar.Connes.Restack
