module

public import Connes.Rim.Rows
public import Connes.Twins.Blocks
public import Connes.Twins.Change

@[expose] public section
/-! TERMINAL §9. Embed into the amplified action and compress back.
Both directions have the same bound on square root energy,
uniformly on operator contractions. -/

namespace MIPStar.Connes.Rim

open ThomGame.Analysis Matrix
open Twins (Full liftAction contract_product contract_adjoint hs_right hs_left energy_sandwich
  energy_adjoint)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ} {U : Fin h → UnitaryMatrix d} {Q : Fin n → CMatrix d}

set_option exponentiation.threshold 1024

noncomputable def embed (R : Stack.Column U Q m) (X : CMatrix m) : Full n d :=
  liftJ R * X * (liftJ R)ᴴ

noncomputable def compress (R : Stack.Column U Q m) (Z : Full n d) : CMatrix m :=
  (liftJ R)ᴴ * Z * liftJ R

theorem embed_contract (R : Stack.Column U Q m) {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    ‖embed R X‖ ≤ 1 :=
  contract_product (contract_product (liftJ_contract R) hx) (contract_adjoint (liftJ_contract R))

theorem compress_contract (R : Stack.Column U Q m) {Z : Full n d} (hz : ‖Z‖ ≤ 1) :
    matrixOpNorm (compress R Z) ≤ 1 :=
  contract_product (contract_product (contract_adjoint (liftJ_contract R)) hz) (liftJ_contract R)

theorem compress_embed (R : Stack.Column U Q m) (X : CMatrix m) :
    compress R (embed R X) = X := by
  unfold compress embed
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, liftJ_gram, Matrix.one_mul,
    Matrix.mul_assoc, liftJ_gram, Matrix.mul_one]

theorem compress_distance (R : Stack.Column U Q m) (X : CMatrix m) (Z : Full n d) :
    rectHSNorm d (X - compress R Z) ≤ rectHSNorm d (embed R X - Z) := by
  have he : X - compress R Z = (liftJ R)ᴴ * (embed R X - Z) * liftJ R := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    exact congrArg (· - compress R Z) (compress_embed R X).symm
  rw [he]
  exact (hs_right d _ (liftJ_contract R)).trans (hs_left d (contract_adjoint (liftJ_contract R)) _)

/-- The original inclusion energies add exactly under the amplified action. -/
theorem liftJ_energy (R : Stack.Column U Q m) :
    matrixIntertwiningEnergy d R.v (liftAction n U) (liftJ R) ≤ ∑ i, matrixCoordinateEnergy U (Q i) := by
  have he := matrixIntertwiningEnergy_blockColumn d R.v (κ := fun _ : Fin n => Fin d)
    (fun k _ => U k) R.J
  exact he.trans_le R.pieces_energy

section
variable {e : ℝ} (he : 0 ≤ e) (hb : ∑ i, matrixCoordinateEnergy U (Q i) ≤ (e/2)^2)
include he hb

theorem liftJ_root (R : Stack.Column U Q m) :
    Real.sqrt (matrixIntertwiningEnergy d R.v (liftAction n U) (liftJ R)) ≤
      e/2 :=
  Real.sqrt_le_iff.mpr ⟨div_nonneg he (by norm_num), (liftJ_energy R).trans hb⟩

theorem embed_root [NeZero h] (R : Stack.Column U Q m) {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) (embed R X)) ≤
      Real.sqrt (matrixIntertwiningEnergy d R.v R.v X) + e := by
  have ht := energy_sandwich d R.v (liftAction n U) (liftJ_contract R)
    (show ‖X‖ ≤ 1 from hx)
  refine ht.trans ?_
  linarith only [liftJ_root he hb R]

theorem compress_root [NeZero h] (R : Stack.Column U Q m) {Z : Full n d} (hz : ‖Z‖ ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy d R.v R.v (compress R Z)) ≤
      Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) Z) +
        e := by
  have ht := energy_sandwich d (liftAction n U) R.v (contract_adjoint (liftJ_contract R)) hz
  rw [conjTranspose_conjTranspose, energy_adjoint] at ht
  unfold compress
  linarith only [ht, liftJ_root he hb R]

end

end MIPStar.Connes.Rim
