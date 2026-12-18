module

public import Connes.Twins.Amp
public import Connes.Twins.Signs
public import Connes.Stack.Column

@[expose] public section
/-! TERMINAL §9. The two random signs factor through signed rows of
inclusions. Their row Grams are the original sum of covering projections. -/

namespace MIPStar.Connes.Rim

open ThomGame.Analysis Matrix Finset
open Twins (Index)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} {U : Fin h → UnitaryMatrix d} {Q : Fin n → CMatrix d}

/-- Isometric embedding into the copies of the initial ambient space. -/
noncomputable def liftJ (R : Stack.Column U Q m) : Matrix (Index n d) (Fin m) ℂ :=
  matrixBlockColumn (κ := fun _ : Fin n => Fin d) R.J

theorem liftJ_gram (R : Stack.Column U Q m) : (liftJ R)ᴴ * liftJ R = 1 := by
  rw [liftJ, matrixBlockColumn_gram]
  simp only [R.initial, R.sum_one]

theorem liftJ_contract (R : Stack.Column U Q m) : ‖liftJ R‖ ≤ 1 := by
  have he : ‖(liftJ R)ᴴ * liftJ R‖ ≤ 1 := by rw [liftJ_gram]; exact matrixOpNorm_one_le
  rw [l2_opNorm_conjTranspose_mul_self] at he
  nlinarith only [he]

theorem liftJ_block (R : Stack.Column U Q m) (X : CMatrix m) (i j : Fin n) :
    Twins.block (liftJ R * X * (liftJ R)ᴴ) i j = R.J i * X * (R.J j)ᴴ := rfl

theorem inclusion_support (R : Stack.Column U Q m) (i : Fin n) : R.J i * R.E i = R.J i := by
  rw [← R.initial]
  apply matrixPartialIsometry_mul_initial
  rw [R.initial]
  exact R.projection i

theorem inclusion_cross (R : Stack.Column U Q m) {i j : Fin n} (hij : i ≠ j) :
    R.J i * (R.J j)ᴴ = 0 := by
  have he : R.E j * (R.J j)ᴴ = (R.J j)ᴴ := by
    simpa only [conjTranspose_mul, (R.projection j).isSelfAdjoint.isHermitian.eq] using
      congrArg Matrix.conjTranspose (inclusion_support R j)
  calc
    _ = R.J i * (R.E i * R.E j) * (R.J j)ᴴ := by
      rw [← Matrix.mul_assoc, inclusion_support, Matrix.mul_assoc, he]
    _ = 0 := by rw [R.orthogonal hij, Matrix.mul_zero, Matrix.zero_mul]

theorem signed_gram (R : Stack.Column U Q m) (ε : Fin n → Bool) :
    finiteSignSum R.J ε * (finiteSignSum R.J ε)ᴴ = ∑ i, Q i := by
  simp only [finiteSignSum, conjTranspose_sum, conjTranspose_smul, star_trivial]
  rw [Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, finiteSign_sq, one_smul, R.final]
  · intro j _ hji
    rw [Matrix.smul_mul, Matrix.mul_smul, inclusion_cross R hji.symm, smul_zero, smul_zero]
  · simp

theorem signed_action (R : Stack.Column U Q m) (X : CMatrix m) (δ ε : Fin n → Bool) :
    finiteSignSum (fun i => finiteSignSum
        (Twins.block (liftJ R * X * (liftJ R)ᴴ) i) δ) ε =
      finiteSignSum R.J ε * X * (finiteSignSum R.J δ)ᴴ := by
  simp only [finiteSignSum, liftJ_block, conjTranspose_sum, conjTranspose_smul, star_trivial]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum]
  simp only [Matrix.mul_smul]

end MIPStar.Connes.Rim
