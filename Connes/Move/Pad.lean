module

public import Connes.Move.Interface
public import Connes.GyzInterface

@[expose] public section
/-! A common dimension enlargement for FINITE2.md §7.
Pad every unitary by the identity on the same spare space. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d h : ℕ}

/-- Inclusion of the original coordinates into the larger matrix. -/
def inclusion (d : ℕ) : Matrix (Fin (size d)) (Fin d) ℂ :=
  (fromRows (1 : CMatrix d) (0 : Matrix (Fin (extra d)) (Fin d) ℂ)).submatrix
    finSumFinEquiv.symm id

theorem inclusion_iso (d : ℕ) : (inclusion d)ᴴ * inclusion d = 1 := by
  let e : Fin (size d) ≃ Fin d ⊕ Fin (extra d) := finSumFinEquiv.symm
  let K := fromRows (1 : CMatrix d) (0 : Matrix (Fin (extra d)) (Fin d) ℂ)
  change (K.submatrix e id)ᴴ * (K.submatrix e id) = 1
  rw [conjTranspose_submatrix,submatrix_mul_equiv Kᴴ K id e id,submatrix_id_id]
  unfold K
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  simp

/-- Block diagonal extension by the identity. -/
def extend (A : CMatrix d) : CMatrix (size d) :=
  inclusion d * A * (inclusion d)ᴴ + (1 - inclusion d * (inclusion d)ᴴ)

theorem extend_one : extend (1 : CMatrix d) = 1 := by
  rw [extend,Matrix.mul_one,add_sub_cancel]

theorem extend_adj (A : CMatrix d) : (extend A)ᴴ = extend Aᴴ := by
  simp only [extend,conjTranspose_add,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem extend_left (A : CMatrix d) :
    (inclusion d)ᴴ * extend A = A * (inclusion d)ᴴ := by
  rw [extend,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,inclusion_iso,Matrix.one_mul,← Matrix.mul_assoc,
    inclusion_iso,Matrix.one_mul,sub_self,add_zero]

theorem extend_right (A : CMatrix d) :
    extend A * inclusion d = inclusion d * A := by
  have h := congrArg Matrix.conjTranspose (extend_left Aᴴ)
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,extend_adj] using h

theorem extend_mul (A B : CMatrix d) : extend A * extend B = extend (A * B) := by
  conv_lhs => rhs; rw [extend]
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,extend_right,Matrix.mul_sub,
    Matrix.mul_one,← Matrix.mul_assoc,extend_right,extend,extend]
  simp only [Matrix.mul_assoc]
  abel

/-- The monoid homomorphism used for both finite tuples. -/
def pad (d : ℕ) : UnitaryMatrix d →* UnitaryMatrix (size d) where
  toFun u := ⟨extend u.val,Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [star_eq_conjTranspose,extend_adj,extend_mul,show u.valᴴ * u.val = 1 from u.prop.1,
      extend_one])⟩
  map_one' := Subtype.ext extend_one
  map_mul' u v := Subtype.ext (extend_mul u.val v.val).symm

theorem pad_left (u : UnitaryMatrix d) :
    (inclusion d)ᴴ * (pad d u).val = u.val * (inclusion d)ᴴ := extend_left _

theorem pad_right (u : UnitaryMatrix d) :
    (pad d u).val * inclusion d = inclusion d * u.val := extend_right _

theorem pad_sub (u v : UnitaryMatrix d) :
    (pad d u).val - (pad d v).val = inclusion d * (u.val-v.val) * (inclusion d)ᴴ := by
  change extend u.val - extend v.val = _
  rw [extend,extend,add_sub_add_right_eq_sub,Matrix.mul_sub,Matrix.sub_mul]

/-- Changing only the denominator rescales the squared trace norm. -/
theorem renorm_sq {ι κ : Type} [Fintype ι] [Fintype κ] [NeZero d]
    (n : ℕ) (X : Matrix ι κ ℂ) :
    rectHSNorm n X ^ 2 = ((d : ℝ) / n) * rectHSNorm d X ^ 2 := by
  rw [rectHSNorm_sq,rectHSNorm_sq]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [div_mul_div_comm,mul_comm (d : ℝ),mul_div_mul_right _ _ hd]

theorem pad_rect (r : ℕ) (u v : UnitaryMatrix d) :
    rectHSNorm r ((pad d u).val - (pad d v).val) = rectHSNorm r (u.val - v.val) := by
  rw [pad_sub,rectHSNorm_mul_frame_adjoint _ (inclusion_iso _),
    rectHSNorm_frame_mul _ (inclusion_iso _)]

/-- Exact distance ratio on the two unitary groups. -/
theorem pad_dist_sq [NeZero d] (u v : UnitaryMatrix d) :
    unitaryDist (pad d u) (pad d v)^2 = ((d : ℝ) / size d) * unitaryDist u v ^ 2 := by
  rw [unitaryDist,unitaryDist,← rectHSNorm_eq_hsNorm,renorm_sq (d := d),pad_rect]
  rfl

#print axioms pad
#print axioms pad_dist_sq

end
end MIPStar.Connes.Move
