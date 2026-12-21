import Connes.FocusWords
import Connes.CrownWitness

/-! FOCUS §3. Renormalize the corner after recovering signed words.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
open Crown
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

namespace Sharp
variable (g : Sharp T ε)

theorem size_le (i : I) : size (g.atC i) ≤ size (g.atC 0) + 32*ε := by
  have h := Close.bound (g.to_zero i)
  rwa [size,size,L,R,rectHSNorm_unitary_mul,rectHSNorm_mul_unitary] at h

theorem concentrated (ht : size T = 1) : 1/2 ≤ size (g.atC 0)+32*ε := by
  have v (i : I) : size ((g.p 0).P i*T) ≤ size (g.atC 0)+32*ε := by
    simpa only [atC,Obs.E,gray_gray] using g.size_le (gray i)
  have u := Energy.rows (g.p 0) T
  have e : size T ^ 2 ≤ ∑ _i : I, (size (g.atC 0)+32*ε)^2 := by
    rw [u]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (v i) 2
  rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
  have h := (rectHSNorm_nonneg 1 _).trans (v 0)
  nlinarith only [h,e]

theorem origin_large (ht : size T = 1) (hε : 2048*ε ≤ 1) :
    31/64 ≤ size (g.atC 0) := by
  linarith only [g.concentrated ht,hε]

#print axioms origin_large
end Sharp

section
variable {n m d k b r : ℕ} {ε C : ℝ} {T : Rect d k} {c : Board n m}

end

end
end MIPStar.Connes.Square
