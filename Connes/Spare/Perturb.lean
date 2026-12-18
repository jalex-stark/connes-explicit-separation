module

public import Connes.Spare.Channel

@[expose] public section
/-! Perturb a compression by the distance between two rectangular
contractions. All estimates take place before squaring. -/
namespace MIPStar.Connes.Spare

open Matrix ThomGame.Analysis Crown Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n h : ℕ}

theorem perturb (s : ℕ) {A B : Matrix (Fin m) (Fin n) ℂ} (ha : Move.Small A)
    (hb : Move.Small B) {X : CMatrix n} (hx : matrixOpNorm X ≤ 1) :
    rectHSNorm s (A*X*Aᴴ - B*X*Bᴴ) ≤ 2 * rectHSNorm s (A-B) := by
  have hc := Move.small_op hx
  refine (triangle s _ (B*X*Aᴴ) _).trans ?_
  rw [← Matrix.sub_mul,← Matrix.sub_mul,← Matrix.mul_sub,←conjTranspose_sub,two_mul]
  refine add_le_add ((ha.adj.right s).trans (hc.right s)) ?_
  exact ((hb.mul hc).left s).trans_eq (rectHSNorm_conjTranspose s _)

theorem root_shift [NeZero n] [NeZero h] (U : Fin h → UnitaryMatrix n) (X Y : CMatrix n) :
    Real.sqrt (cost U X) ≤ Real.sqrt (cost U Y) + hsNorm (X-Y) := by
  refine le_trans ?_ (add_le_add le_rfl (matrixCoordinateEnergy_sqrt_le_hsNorm U (X-Y)))
  rw [← Move.energy_cost,← Move.energy_cost,← matrixIntertwiningEnergy_eq_coordinate]
  unfold matrixIntertwiningEnergy
  apply Twins.weighted_triangle _ _ _ (fun _ => rectHSNorm_nonneg _ _)
  intro j
  have he : (U j).val * X - X * (U j).val =
      ((U j).val * Y - Y * (U j).val) +
      ((U j).val * (X-Y) - (X-Y) * (U j).val) := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he]
  exact rectHSNorm_add_le n _ _

end
end MIPStar.Connes.Spare
