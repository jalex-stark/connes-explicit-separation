module

public import Connes.Lines.Orthogonal

@[expose] public section
/-! FINITE2.md §6. Sum the auxiliary equations and pairing inequalities. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {I : Type*} [Fintype I]

theorem pool_solve (G : CMatrix m →ₗ[ℂ] CMatrix m) (U V : I → CMatrix m)
    (hw : ∀ i, U i - G (U i) = delta • V i) :
    (∑ i, U i) - G (∑ i, U i) = delta • ∑ i, V i := by
  rw [map_sum,← sum_sub_distrib,Finset.smul_sum]
  exact sum_congr rfl fun i _ => hw i

theorem pool_pair (G : CMatrix m →ₗ[ℂ] CMatrix m) (A V X : I → CMatrix m)
    (ha : ∀ i, IsStarProjection (A i)) (hl : Pairwise fun i j => A i * A j = 0)
    (hv : ∀ i, A i * V i = V i) (hg : ∀ i, A i * G (V i) = G (V i))
    (hx : ∀ i, A i * X i = X i)
    (hw : ∀ i, hsNorm (V i)^2 / 32 ≤ (metric m).dot (G (V i)) (X i)) :
    hsNorm (∑ i, V i)^2 / 32 ≤ (metric m).dot (G (∑ i, V i)) (∑ i, X i) := by
  classical
  rw [map_sum,orthogonal_sum A _ _ ha hl hg hx,
    matrixOrthogonalRectangles_sum_hsNorm_sq A V ha hl hv,sum_div]
  exact sum_le_sum fun i _ => hw i

variable [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}

/-- Combining every witness incurs no dependence on the size of the matching. -/
theorem many (hs : Twins.NormalSmooth W) (A B X U V : I → CMatrix m)
    (ha : ∀ i, IsStarProjection (A i)) (hb : ∀ i, IsStarProjection (B i))
    (hl : Pairwise fun i j => A i * A j = 0) (hr : Pairwise fun i j => B i * B j = 0)
    (hw : ∀ i, Witness W (A i) (B i) (X i) (U i) (V i)) :
    ∑ i, ((normalizedTrace (A i)).re + (normalizedTrace (B i)).re) ≤ (1/2)^245 := by
  classical
  have hx := matrixOrthogonalRectangles_sum_contraction A B X ha hb hl hr
    (fun i => (hw i).left) (fun i => (hw i).right) (fun i => (hw i).contract)
  have hn := orthogonal_le A X V ha hl (fun i => (hw i).left)
    (fun i => (hw i).eigen) (fun i => (hw i).norm)
  have ho := orthogonal_le A U V ha hl (fun i => (hw i).aux)
    (fun i => (hw i).eigen) (fun i => (hw i).small)
  have hu := pool_solve (heat W steps) U V (fun i => (hw i).solve)
  have hq := matrixOrthogonalRectangles_sum_hsNorm_sq A V ha hl (fun i => (hw i).eigen)
  have hp := pool_pair (heat W steps) A V X ha hl (fun i => (hw i).eigen)
    (fun i => (hw i).image) (fun i => (hw i).left) (fun i => (hw i).pair)
  have ht := test W hs (∑ i, X i) (∑ i, U i) (∑ i, V i) hx hn hu ho
    (hp.trans_eq (heat_adj W steps (∑ i, V i) (∑ i, X i)))
  rw [hq] at ht
  calc
    _ ≤ ∑ i, 2 * hsNorm (V i)^2 := by
      apply sum_le_sum
      intro i _
      rw [(hw i).mass,two_mul]
      exact add_le_add (le_max_left ..) (le_max_right ..)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [ht]

#print axioms many

end
end MIPStar.Connes.Lines
