module

public import Connes.SkewSum
public import Connes.Accel.GridMean

@[expose] public section
/-! SKEW §5. For the final three lamps, almost commutation removes
the central obstruction. The lazy Markov scale is ten. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ConnesSeven ThomGame.Analysis Weighted Finset
variable {d : ℕ} {δ : ℝ}

theorem nonneg (v : UnitaryMatrix d) (X : CMatrix d) :
    0 ≤ (metric d).dot X (loss v X) := by
  rw [FiveSharp.loss_mean]
  apply Accel.mean_pos
  intro n
  have h := FiveSharp.half_form (v^n.val) X
  rw [metric_self] at h
  linarith only [h,sq_nonneg (hsNorm (act (v^n.val) X - X))]

theorem flat_end {a b c r : UnitaryMatrix d} (cy : Near δ (r^3) 1)
    (cd : Near δ (ck c (ad r c)) 1) (i j : Fin 5) (hi : 2 ≤ i.val) (hj : i.val < j.val) :
    Near (5*δ) (ck (![a,b,c,ad r c,ad r⁻¹ c] i) (![a,b,c,ad r c,ad r⁻¹ c] j)) 1 := by
  have hd : δ ≤ 5*δ := by linarith only [cy.pos]
  have ce := cd.conjugate_one r⁻¹
  rw [ad_cancel'] at ce
  have de := ((Near.refl (ad r c)).comm (ad_twice cy c)).symm.trans (cd.conjugate_one r)
  have tr : (i=2 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
  rcases tr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cd.mono hd
  · exact ce.swap.mono hd
  · exact de.mono (by linarith)

theorem gap [NeZero d] (H : Fin 5 → UnitaryMatrix d) (P : Fin 95 → UnitaryMatrix d)
    (mv : ∀ X, ∑ i, loss (H i) X = (10:ℝ) • (X - matrixLazyMarkov P X))
    (ord : ∀ i, Near δ ((H i)^19) 1)
    (c : ∀ i j, Residue.Close δ (2*δ) (H i) (H j))
    (b : ∀ i j : Fin 5, 2 ≤ i.val → i.val < j.val → Near (5*δ) (ck (H i) (H j)) 1) :
    FiniteMatrixWeakGap P (1/200) ((2^13*δ)^2) := by
  intro X hx
  have u := five (metric d) X (fun i => loss (H i) X) δ
    (fun i => nonneg _ X) (fun i j => angled (c i j) hx)
    (fun i j h w => planar (c i j) hx (b i j h w)) (fun i => diagonal (ord i) hx)
  rw [metric_self, mv, (metric d).scale', hs_scale, cost_dot, cost_egy,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at u
  linarith only [u,sq_nonneg δ]

#print axioms gap
end MIPStar.Connes.Skew
