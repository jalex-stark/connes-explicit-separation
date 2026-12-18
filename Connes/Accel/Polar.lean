module

public import Connes.Accel.Path

@[expose] public section
/-! The last polarization in CrownPolar, with the Cauchy estimate
summed over the actual heat path. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d} {q e : ℝ}

private theorem act_sq (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X ^ 2 = 2*((metric d).dot X X - (metric d).dot (act x X) X) := by
  rw [disp,← metric_self,(metric d).sub,(metric d).sub',(metric d).sub',act_dot,
    (metric d).flip X (act x X)]
  ring

theorem Estimate.polar [NeZero d] (h : Estimate U n q X) (x : UnitaryMatrix d) :
    let Y := heat U n X
    disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * hsNorm (X-Y) +
      2*(450*Real.sqrt (cost U X)+30*n*q) * Real.sqrt (cost U (act x⁻¹ Y-Y)) := by
  let Y := heat U n X
  let Q := act x⁻¹ Y
  have l := h.pairing (Q-Y)
  have m := dot_cs (act x X-X) (X-Y)
  rw [(metric d).sub,(metric d).sub',(metric d).sub'] at l m
  change disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * hsNorm (X-Y) +
    2*(450*Real.sqrt (cost U X)+30*n*q) * Real.sqrt (cost U (Q-Y))
  rw [act_sq,act_sq,act_adj x Y Y]
  rw [act_adj x X Y] at m
  change _ ≤ disp x X * hsNorm (X-Y) at m
  change ((metric d).dot X Q - (metric d).dot X Y) -
    ((metric d).dot Y Q - (metric d).dot Y Y) ≤ _ at l
  linarith only [l,m]

theorem relative_scalar {a b p u v : ℝ} (hn : n ≤ 2^21) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : p ≤ 9 * (16*q)) (h2 : u ≤ 1280*e+3*2^21*q)
    (h3 : b ≤ 640*e+2^21*q) (h4 : v ≤ 3192*(16*q))
    (h : a^2 ≤ p^2+2*p*u+2*(450*b+30*n*q)*v) :
    a ≤ e/2 + 2^35*q := by
  have k : (n:ℝ) ≤ 2^21 := by exact_mod_cast hn
  have m : 450*b+30*n*q ≤ 450*(640*e+2^21*q)+30*2^21*q := by
    linarith only [h3,mul_le_mul_of_nonneg_right k hq]
  have l := pow_le_pow_left₀ hp h1 2
  have t := mul_le_mul h1 h2 hu (by positivity)
  have w := mul_le_mul m h4 hv (by positivity)
  apply le_of_not_gt
  intro bad
  have z := pow_lt_pow_left₀ bad (by positivity : 0 ≤ e/2 + 2^35*q)
    (by decide : 2 ≠ (0:ℕ))
  linarith only [h,l,t,w,z,sq_nonneg e,sq_nonneg q,mul_nonneg he hq]

theorem Estimate.relative_one [NeZero d] (h : Estimate U n q X) (hn : n ≤ 2^21)
    (hq : 0 ≤ q) (he : 0 ≤ e) {L : Fin 5 → UnitaryMatrix d}
    (hc : ∀ Z, cost U Z ≤ 6 * ∑ i, disp (L i) Z ^ 2)
    (hx : Real.sqrt (cost U X) ≤ 640*e+2^21*q)
    (hu : hsNorm (X - heat U n X) ≤ 1280*e+3*2^21*q)
    (x : UnitaryMatrix d) (hp : disp x X ≤ 9*(16*q))
    (a : ∀ i, disp (L i) (heat U n X) ≤ 20*(16*q))
    (b : ∀ i, disp (L i) (act x⁻¹ (heat U n X)) ≤ 512*(16*q)) :
    disp x (heat U n X) ≤ e/2 + 2^35*q := by
  apply relative_scalar hn hq he (disp_pos _ _) (hsNorm_nonneg _) (Real.sqrt_nonneg _)
    hp hu hx _ (h.polar x)
  have v (i : Fin 5) : disp (L i) (act x⁻¹ (heat U n X)-heat U n X) ≤ 532*(16*q) := by
    linarith only [disp_sub (L i) (act x⁻¹ (heat U n X)) (heat U n X),a i,b i]
  exact (cost_original hc v).trans_eq (by ring)

#print axioms Estimate.relative_one
end MIPStar.Connes.Accel
