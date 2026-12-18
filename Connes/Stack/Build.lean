module

public import Connes.Stack.Range
public import Connes.Stack.Energy
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §4. Number the basis vectors of the dependent sum, retaining the
same unitaries, projections and energies, to use the matrix pruning API on
Fin m. No extra summands are introduced. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ} {K : Type} [Fintype K] [DecidableEq K]

private noncomputable def renumber (e : Fin m ≃ K) (v : Matrix.unitaryGroup K ℂ) :
    UnitaryMatrix m := by
  refine ⟨v.val.submatrix e e, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  have he : v.valᴴ * v.val = 1 := v.prop.1
  change (v.val.submatrix e e)ᴴ * v.val.submatrix e e = 1
  rw [conjTranspose_submatrix, submatrix_mul_equiv, he, submatrix_one_equiv]

omit [DecidableEq K] in
private theorem renumber_proj (e : Fin m ≃ K) {P : Matrix K K ℂ}
    (hp : IsStarProjection P) : IsStarProjection (P.submatrix e e) := by
  constructor
  · show P.submatrix e e * P.submatrix e e = _
    rw [submatrix_mul_equiv, hp.isIdempotentElem.eq]
  · show (P.submatrix e e)ᴴ = _
    rw [conjTranspose_submatrix, hp.isSelfAdjoint.isHermitian.eq]

omit [Fintype K] in
private theorem renumber_sum (e : Fin m ≃ K) (E : Fin n → Matrix K K ℂ)
    (hs : ∑ i, E i = 1) : ∑ i, (E i).submatrix e e = 1 := by
  have he : ∑ i, (E i).submatrix e e = (∑ i, E i).submatrix e e := by
    ext a b
    simp only [Matrix.sum_apply, submatrix_apply]
  rw [he, hs, submatrix_one_equiv]

private theorem renumber_energy (e : Fin m ≃ K) (U : Fin h → UnitaryMatrix d)
    (v : Fin h → Matrix.unitaryGroup K ℂ) (T : Matrix K (Fin d) ℂ) :
    matrixIntertwiningEnergy d U (fun j => renumber e (v j)) (T.submatrix e id) =
      matrixIntertwiningEnergy d U v T := by
  unfold matrixIntertwiningEnergy
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change rectHSNorm d ((v j).val.submatrix e e * T.submatrix e id -
    T.submatrix e id * (U j).val)^2 = _
  rw [submatrix_mul_equiv]
  exact congrArg (fun x => x^2)
    (rectHSNorm_reindex d e.symm (Equiv.refl _) ((v j).val * T - T * (U j).val))

/-- Use one common basis numbering for the column, all labels and all unitaries. -/
theorem build_with (U : Fin h → UnitaryMatrix d) {Q : Fin n → CMatrix d}
    (hQ : ∀ i, IsStarProjection (Q i)) (e : Fin m ≃ MatrixProjectionSumIndex hQ) :
    Nonempty (Column U Q m) := by
  let E : Fin n → CMatrix m := fun i => (label hQ i).submatrix e e
  let T := (matrixProjectionColumn hQ).submatrix e id
  let v₀ := fun j => matrixProjectionBlockUnitary d hQ (U j)
  let v := fun j => renumber e (v₀ j)
  have hE (i : Fin n) : IsStarProjection (E i) :=
    renumber_proj e (matrixBlockLabel_projection i)
  have hs : ∑ i, E i = 1 := renumber_sum e (label hQ) matrixBlockLabel_sum
  have hred (i : Fin n) (j : Fin h) : Commute (E i) (v j).val := by
    have he : label hQ i * (v₀ j).val = (v₀ j).val * label hQ i :=
      (matrixProjectionBlockUnitary_commute d hQ (U j) i).eq.symm
    change (label hQ i).submatrix e e * (v₀ j).val.submatrix e e =
      (v₀ j).val.submatrix e e * (label hQ i).submatrix e e
    rw [submatrix_mul_equiv, submatrix_mul_equiv, he]
  have ht : matrixIntertwiningEnergy d U v T ≤ ∑ i, matrixCoordinateEnergy U (Q i) :=
    (renumber_energy e U v₀ (matrixProjectionColumn hQ)).trans_le
      (matrixProjectionColumn_energy_le d hQ U)
  have hsize := Fintype.card_congr e
  rw [Fintype.card_fin, matrixProjectionSumIndex_card] at hsize
  refine ⟨{
    size := hsize, E := E, projection := hE, orthogonal := ?_, sum_one := hs
    J := fun i => Tᴴ * E i, initial := ?_, final := ?_, v := v, reducing := hred
    T := T, stack := ?_, gram := ?_, column_energy := ht
    pieces_energy := (pieces_energy d U v T E hE hs hred).trans_le ht }⟩
  · intro i j hij
    have hj : label hQ i * label hQ j = 0 := matrixBlockLabel_orthogonal hij
    dsimp only [E]
    rw [submatrix_mul_equiv, hj]
    rfl
  · intro i
    rw [conjTranspose_mul, conjTranspose_conjTranspose, (hE i).isSelfAdjoint.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc T Tᴴ]
    have hTT : T * Tᴴ = (matrixProjectionColumn hQ * (matrixProjectionColumn hQ)ᴴ).submatrix
        e e := by dsimp only [T]; rw [conjTranspose_submatrix]; rfl
    rw [hTT, ← Matrix.mul_assoc]
    dsimp only [E]
    rw [submatrix_mul_equiv, submatrix_mul_equiv, label_rows]
  · intro i
    rw [conjTranspose_mul, conjTranspose_conjTranspose, (hE i).isSelfAdjoint.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (E i) (E i), (hE i).isIdempotentElem.eq,
      ← Matrix.mul_assoc]
    dsimp only [T, E]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      label_gram, submatrix_id_id]
  · simp only [conjTranspose_mul, (hE _).isSelfAdjoint.isHermitian.eq,
      conjTranspose_conjTranspose, ← Matrix.sum_mul, hs, Matrix.one_mul]
  · dsimp only [T]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, matrixProjectionColumn_gram,
      submatrix_id_id]

/-- An isometric inclusion of each original summand into dimension d. -/
theorem build (U : Fin h → UnitaryMatrix d) {Q : Fin n → CMatrix d}
    (hQ : ∀ i, IsStarProjection (Q i)) : ∃ m : ℕ, Nonempty (Column U Q m) :=
  ⟨_, build_with U hQ (Fintype.equivFin _).symm⟩

#print axioms build

end MIPStar.Connes.Stack
