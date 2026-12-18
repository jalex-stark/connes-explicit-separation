module

public import Connes.CrownClosest

@[expose] public section
/-! FINITE2 (3). Complete both finite smoothing arguments. No hypothesis
about existence or correctness of a sum of squares is used in this file. -/

namespace MIPStar.Connes.Crown

open ThomGame.Analysis Finset RootSOS
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ}

/-- Composition on finite amplifications, as in GYZ FiniteUCPSandwich. -/
def applyAfter (f g : CMatrix d →CP CMatrix d) : CMatrix d →CP CMatrix d where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_cstarMatrix_nonneg' := by
    intro k X hx
    change 0 ≤ (X.map g.toLinearMap).map f.toLinearMap
    exact f.map_cstarMatrix_nonneg' k _ (g.map_cstarMatrix_nonneg' k X hx)

namespace Base

variable {δ s β : ℝ} {n : ℕ} {B : Base d} {X : CMatrix d}

/-- Composite of the shear heat channel, rotation twirl and positive heat channel. -/
def smooth (B : Base d) (n : ℕ) : CMatrix d →CP CMatrix d :=
  applyAfter (matrixMarkovPowerCP B.powers n)
    (applyAfter (rotateCP B.r) (matrixMarkovPowerCP B.shears n))

theorem smooth_eq (B : Base d) (n : ℕ) (X : CMatrix d) :
    B.smooth n X = heat B.powers n (B.middle n X) := rfl

theorem smooth_trace [NeZero d] (B : Base d) (n : ℕ) (X : CMatrix d) :
    normalizedTrace (B.smooth n X) = normalizedTrace X := by
  rw [smooth_eq, heat, matrixLazyMarkov_pow_trace, middle, rotate_trace,
    heat, matrixLazyMarkov_pow_trace]

theorem smooth_one [NeZero d] (B : Base d) (n : ℕ) : B.smooth n 1 = 1 := by
  have t : rotateMap B.r 1 = 1 := by
    rw [rotate_eq]
    simp only [act, matrixUnitaryConjugation_one]
    module
  simp only [smooth_eq, middle, heat, matrixLazyMarkov_pow_one, t]

theorem small_all (h : B.Small X s) (k : B.Other X s) : ∀ i, disp (B.G i) X ≤ s := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact k.1
  · exact k.2.1
  · exact k.2.2.1
  · exact k.2.2.2

theorem smooth_dist [NeZero d] (u : Good B.powers n s) (v : Good B.shears n s)
    (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X-B.smooth n X) ≤ 1024 * Real.sqrt (cost B.G X) + 2*s := by
  rw [smooth_eq]
  apply (triangle _ (heat B.powers n X) _).trans
  rw [← map_sub]
  have k := matrixLazyMarkov_pow_hsNorm_le B.powers n (X-B.middle n X)
  have r : hsNorm (X-B.middle n X) ≤ disp B.r X + hsNorm (X-heat B.shears n X) :=
    rotate_dist B.r X _
  change hsNorm (heat B.powers n (X-B.middle n X)) ≤ _ at k
  linarith only [k,r,(u X hx).1,(v X hx).1,B.weighted_distance X]

private theorem pos_dist (u : Good B.powers n s) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X-heat B.powers n X) ≤ 1024 * Real.sqrt (cost B.H X) + s := by
  have a := B.powers_le X
  rw [cost_sum] at a
  norm_num at a
  have p : Real.sqrt (cost B.powers X) ≤ 12*Real.sqrt (cost B.H X) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by
      linarith only [a,cost_pos B.H X, Real.sq_sqrt (cost_pos B.H X)]⟩
  linarith only [p,(u X hx).1,Real.sqrt_nonneg (cost B.H X)]

variable [NeZero d]

theorem smooth_res (g : B.Inputs δ) (u : Good B.powers n s) (v : Good B.shears n s)
    (w : δ ≤ s) (m : 20*s ≤ β) (hp : 0 ≤ β) (q : 2^21*s ≤ β^2)
    (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (B.smooth n X)) ≤ β := by
  rw [smooth_eq]
  have ho : matrixOpNorm (B.middle n X) ≤ 1 := rotate_op _ (heat_op _ _ hx)
  have h := other_heat g v hx
  have t (i : Fin 9) (e : disp (B.G i) (B.middle n X) ≤ 5*s+4*δ) :
      disp (B.G i) (heat B.powers n (B.middle n X)) ≤ β :=
    (sq_le_sq₀ (disp_pos _ _) hp).mp
      ((g.kept u w ho i (by linarith only [w,e])).trans q)
  have a := (small_heat u ho).mono m
  refine (cost_sup _ _ (small_all a ?_)).trans (by linarith)
  exact ⟨t 5 h.1,t 6 h.2.1,t 7 h.2.2.1,t 8 h.2.2.2⟩

private theorem kappa_root : (Real.sqrt ((1/2 : ℝ)^20))⁻¹ = 1024 := by
  rw [show (1/2 : ℝ)^20 = (1/1024)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The two quantitative inputs for a finite ALT theorem at any admissible n. -/
theorem Inputs.channels (g : B.Inputs δ) (u : Good B.powers n s) (v : Good B.shears n s)
    (w : δ ≤ s) (m : 20*s ≤ β) (hp : 0 ≤ β) (q : 2^21*s ≤ β^2) :
    FiniteUCPDefectControl B.H (matrixMarkovPowerCP B.powers n).toLinearMap ((1/2)^20) β ∧
    FiniteUCPDefectControl B.G (B.smooth n).toLinearMap ((1/2)^20) β := by
  have t := g.pos
  refine ⟨⟨hp, ?_, ?_⟩,⟨hp, ?_, ?_⟩⟩
  · intro X hx
    rw [kappa_root, ← cost_egy]
    exact (pos_dist u hx).trans (add_le_add le_rfl (by linarith))
  · intro X hx
    rw [← cost_egy]
    exact (cost_sup _ _ (small_heat u hx)).trans (by linarith)
  · intro X hx
    rw [kappa_root, ← cost_egy]
    exact (smooth_dist u v hx).trans (add_le_add le_rfl (by linarith))
  · intro X hx
    rw [← cost_egy]
    exact smooth_res g u v w m hp q hx

#print axioms smooth_trace
#print axioms smooth_one
#print axioms Inputs.channels

end Base
end
end MIPStar.Connes.Crown
