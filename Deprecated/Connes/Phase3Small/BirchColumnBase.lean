import Deprecated.Connes.Phase3Small.BirchMeasureBase

/-! Conjugating a suppressed-side check through the first control
interchanges the two Bob signs on that side. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Weft Matrix
open Win (sign side)
noncomputable section
variable {d k : ℕ} {T Z : Rect d k} {ε h : ℝ}
    {s : Attempt page T ε} {x : Fin 51} {y : Fin 31} {i j b : I}

theorem doubled (P : Obs k) (b : I) (T : Rect d k) :
    T*P.P b + T*P.P b =
      T*part P 0 (sign b 0) + pm (sign b 1) • (T*part P 0 (sign b 0)*(P.row 1).val) := by
  rw [← Tack.diagonal,← Matrix.mul_assoc,row_two,Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_smul,two_smul]
  cases w : sign b 1
  · rw [show part P 1 false = 1 - part P 1 true by rw [← halves P 1]; abel,
      Matrix.mul_sub,Matrix.mul_one,show pm false = 1 from rfl, one_smul]
    abel
  · rw [show pm true = -1 from rfl,neg_one_smul]
    abel

end
end MIPStar.Connes.Phase3Small.Birch
