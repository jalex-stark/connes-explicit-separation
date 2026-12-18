module

public import Connes.Remedy.Interface

/-! A tuple realizing the half-and-half average of two coordinate energies. -/

@[expose] public section
namespace MIPStar.Connes.Remedy

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {m h l : ℕ}

abbrev Index (h l : ℕ) := (Fin h × Fin l) ⊕ (Fin l × Fin h)

noncomputable def mix (v : Fin h → UnitaryMatrix m) (R : Fin l → UnitaryMatrix m)
    (x : Index h l) : UnitaryMatrix m :=
  Sum.elim (fun i => v i.1) (fun i => R i.1) x

noncomputable def blend (v : Fin h → UnitaryMatrix m) (R : Fin l → UnitaryMatrix m)
    (i : Fin (Fintype.card (Index h l))) : UnitaryMatrix m :=
  mix v R ((Fintype.equivFin _).symm i)

theorem reducing {v : Fin h → UnitaryMatrix m} {R : Fin l → UnitaryMatrix m} {P : CMatrix m}
    (hv : ∀ i, Commute P (v i).val) (hr : ∀ j, Commute P (R j).val) :
    ∀ i, Commute P (blend v R i).val := by
  intro i
  unfold blend
  cases (Fintype.equivFin (Index h l)).symm i with
  | inl j => exact hv j.1
  | inr j => exact hr j.1

theorem sum_blend (v : Fin h → UnitaryMatrix m) (R : Fin l → UnitaryMatrix m)
    (f : UnitaryMatrix m → ℝ) :
    (∑ i, f (blend v R i)) = l * (∑ i, f (v i)) + h * (∑ i, f (R i)) := by
  have ht := (Fintype.equivFin (Index h l)).symm.sum_comp fun i => f (mix v R i)
  refine ht.trans ?_
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,mix,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]

theorem energy_blend [NeZero h] [NeZero l] (v : Fin h → UnitaryMatrix m)
    (R : Fin l → UnitaryMatrix m) (X : CMatrix m) :
    2 * matrixCoordinateEnergy (blend v R) X =
      matrixCoordinateEnergy v X + matrixCoordinateEnergy R X := by
  unfold matrixCoordinateEnergy lazyMarkovWeight
  rw [sum_blend v R (fun W => hsNorm (W.val * X - X * W.val)^2)]
  simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul]
  have hh : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have hl : (l:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  rw [mul_comm (l:ℝ) (h:ℝ), ←two_mul]
  field_simp

end MIPStar.Connes.Remedy
