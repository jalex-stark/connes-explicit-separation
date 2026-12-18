module

public import Connes.Weighted.Surface
public import Connes.Weighted.Dyadic

@[expose] public section
/-! Select a nonzero square spectral layer controlling the surface
and one supplemental positive linear functional simultaneously. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Matrix MeasureTheory Finset
open Set (Ioi)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] {d : ℕ} {D : CMatrix d}

theorem quarter_ratio {x : ℝ} {n : ℕ} (h : x ≤ tiny (n+2)) : x / tiny n ≤ 1/4 := by
  rw [div_le_iff₀ (tiny_pos n)]
  refine h.trans_eq ?_
  rw [tiny_plus, show tiny 2 = 1/4 by norm_num [tiny], mul_comm]

theorem ratio_le {x y : ℝ} {n : ℕ} (h : x / tiny (n*2) ≤ y^2) :
    x ≤ (budget n y)^2 := by
  rw [budget_sq, budget, mul_comm]
  exact (div_le_iff₀ (tiny_pos _)).mp h

theorem pick [NeZero d] (h : IsHermitian D) (hD : hsNorm D = 1)
    (U : ι → UnitaryMatrix d) {r : ℝ} (hu : ∀ i, disp (U i) D ≤ r)
    (p : CMatrix d →ₗ[ℝ] ℝ) (hp : ∀ X, 0 ≤ X → 0 ≤ p X)
    {m n : ℕ} (hm : Fintype.card ι * (2*r) ≤ tiny (m*2+2))
    (hn : p (D^2) ≤ tiny (n*2+2)) :
    ∃ P : CMatrix d, IsStarProjection P ∧ 0 < hsNorm P ∧
      (∀ i, disp (U i) P ≤ budget m (hsNorm P)) ∧
      p P ≤ (budget n (hsNorm P))^2 := by
  obtain ⟨ia,ha⟩ := mass_layer h
  obtain ⟨ib,hb⟩ := surface_layer h hD U hu
  obtain ⟨ic,hc⟩ := layer p h
  let S := matrixSquareSpectralCut D
  let b (s : ℝ) := surface U (S s) / tiny (m*2)
  let c (s : ℝ) := p (S s) / tiny (n*2)
  have ib' : IntegrableOn b (Ioi (0:ℝ)) := ib.div_const _
  have ic' : IntegrableOn c (Ioi (0:ℝ)) := ic.div_const _
  have hb' : (∫ s in Ioi (0:ℝ), b s) ≤ 1/4 := by
    unfold b
    rw [integral_div]
    exact quarter_ratio (hb.trans hm)
  have hc' : (∫ s in Ioi (0:ℝ), c s) ≤ 1/4 := by
    unfold c S
    rw [integral_div,hc]
    exact quarter_ratio hn
  have ex : ∃ s : ℝ, b s + c s < hsNorm (S s)^2 := by
    by_contra! he
    have hi := integral_mono ia (ib'.add ic') he
    simp only [Pi.add_apply] at hi
    rw [ha,hD,one_pow, integral_add ib' ic'] at hi
    linarith only [hi,hb',hc']
  obtain ⟨s,hs⟩ := ex
  have hs' : IsStarProjection (S s) := matrixSquareSpectralCut_isStarProjection h s
  have pb : 0 ≤ b s := div_nonneg (surface_nonneg _ _) (tiny_pos _).le
  have pc : 0 ≤ c s := div_nonneg (hp _ hs'.nonneg) (tiny_pos _).le
  have hnz : 0 < hsNorm (S s) := by
    apply (hsNorm_nonneg _).lt_of_ne
    intro e
    rw [← e] at hs
    linarith only [pb,pc,hs]
  refine ⟨S s,hs',hnz,?_, ratio_le (show c s ≤ hsNorm (S s)^2 by linarith only [hs,pb])⟩
  intro i
  exact (sq_le_sq₀ (disp_pos _ _) (budget_nonneg _ hnz.le)).mp
    ((surface_single U _ i).trans (ratio_le
      (show b s ≤ hsNorm (S s)^2 by linarith only [hs,pc])))

#print axioms pick
end MIPStar.Connes.Weighted
