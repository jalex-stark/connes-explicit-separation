import Connes.CrownScale
import Connes.CrownPolar
import Connes.CrownSmooth

/-! Relative smoothing, analytic part. One directional compression
estimate needs just the H-costs of two tests and the shift of the middle
vector. We give a bound independent of the chosen presentation. -/
namespace MIPStar.Connes.Crown

open AltPort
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

end
end MIPStar.Connes.Crown
