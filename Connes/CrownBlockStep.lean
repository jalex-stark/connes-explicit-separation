module

public import Connes.CrownScale
public import Connes.CrownPolar
public import Connes.CrownSmooth

@[expose] public section
/-! Relative smoothing, analytic part. One directional compression
estimate needs just the H-costs of two tests and the shift of the middle
vector. We give a bound independent of the chosen presentation. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
noncomputable section
variable {d h n : ℕ} {s e : ℝ} {X Y Z : CMatrix d} {x : UnitaryMatrix d}
  {U : Fin h → UnitaryMatrix d}

theorem cost_upper {b : ℝ} (p : Real.sqrt (cost U X) ≤ b) : cost U X ≤ b^2 :=
  (Real.sqrt_le_iff.mp p).2

theorem cost_original {L : Fin 5 → UnitaryMatrix d}
    (hc : ∀ X, cost U X ≤ 6 * ∑ i, disp (L i) X ^ 2)
    (a : ∀ i, disp (L i) X ≤ s) : Real.sqrt (cost U X) ≤ 6*s := by
  have t := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (disp_pos _ _) (a i) 2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at t
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) ((disp_pos _ _).trans (a 0)),
    by linarith only [hc X,t,sq_nonneg s]⟩

/-- Use the same estimate for the original and the split six-letter
presentation. The middle matrix X need have no prescribed normalization. -/
theorem relative_one [NeZero d] [NeZero h] {L : Fin 5 → UnitaryMatrix d}
    (hc : ∀ X, cost U X ≤ 6 * ∑ i, disp (L i) X ^ 2)
    (hn : n ≤ 2^26) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hy : Y = heat U n X) (pz : ∀ i, disp (L i) Z ≤ 6*e)
    (m : hsNorm (Z-X) ≤ 1024*e+2*s) (f : hsNorm (Z-Y) ≤ 1024*e+2*s)
    (p : disp x X ≤ 9*s) (a : ∀ i, disp (L i) Y ≤ 20*s)
    (b : ∀ i, disp (L i) (act x⁻¹ Y) ≤ 512*s) :
    disp x Y ≤ e/256 + 2^86*s := by
  have u : hsNorm (X-Y) ≤ 2048*e + 4*s := by
    have r := triangle X Z Y
    rw [hsNorm_sub_comm X Z] at r
    linarith only [r,m,f]
  have w : Real.sqrt (cost U X) ≤ 2^15*(e+s) := by
    have k : ∀ i, disp (L i) X ≤ 4096*(e+s) := fun i => by
      linarith only [disp_move (L i) Z X,pz i,m,hs,he]
    exact (cost_original hc k).trans (by linarith only [hs,he])
  have r : Real.sqrt (cost U (act x⁻¹ Y-Y)) ≤ 2^12*s := by
    have k : ∀ i, disp (L i) (act x⁻¹ Y-Y) ≤ 532*s := fun i => by
      linarith only [disp_sub (L i) (act x⁻¹ Y) Y,b i,a i]
    exact (cost_original hc k).trans (by linarith only [hs])
  apply relative_numbers hn hs he (disp_pos _ _) (hsNorm_nonneg _) (cost_pos _ _)
    (cost_pos _ _) p u (cost_upper w) (cost_upper r)
  rw [hy]
  exact near_relative U n x X

#print axioms relative_one

end
end MIPStar.Connes.Crown
