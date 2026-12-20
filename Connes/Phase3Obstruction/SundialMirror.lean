import Connes.Phase3Obstruction.SundialChannel

/-! For the early five-generator channel the lower-energy error
term matters more than the coefficient of the Dirichlet form.
Use the shorter direction directly, then Orbit.orbitMirror. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Crown.Grid Weighted Heat Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {δ : ℝ}

theorem shortOrbit (x : UnitaryMatrix d) (X : CMatrix d) :
    (∑ i : F, disp (x^i.val) X^2) ≤ 600*disp x X^2 + 9100*disp (x^19) X^2 := by
  have h (m : ℕ) (hm : m ≤ 19) :
      disp (x^m) X^2 + disp (x^(19-m)) X^2 ≤
        2001/1000*m^2*disp x X^2+1001*disp (x^19) X^2 := by
    linarith only [pow_le_pow_left₀ (disp_pos _ _) (disp_pow x m X) 2,orbitMirror x X m hm]
  have z := pow_le_pow_left₀ (disp_pos _ _) (disp_pow x 0 X) 2
  rw [orbitSumEq (fun m => disp (x^m) X^2)]
  simp only [sum_range_succ,sum_range_zero]
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat,Nat.cast_zero] at z h1 h2 h3 h4 h5 h6 h7 h8 h9
  linarith only [z,h1,h2,h3,h4,h5,h6,h7,h8,h9,sq_nonneg (disp x X),sq_nonneg (disp (x^19) X)]

theorem shortSeries {L : Fin 5 → UnitaryMatrix d} {U : Fin 95 → UnitaryMatrix d}
    (a : Series L U δ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    cost U X ≤ 8/5*totalFive L X + 480*δ^2 := by
  have u (i : Fin 5) : disp (L i ^ 19) X ≤ 2*δ := by
    have k := (a.order i).disp hx
    have v := disp_pow (L i) 0 X
    rw [pow_zero,Nat.cast_zero,zero_mul] at v
    linarith only [k,v]
  have p (i : Fin 5) : (∑ j : F, disp (L i ^ j.val) X^2) ≤
      600*disp (L i) X^2 + 36400*δ^2 := by
    linarith only [shortOrbit (L i) X,pow_le_pow_left₀ (disp_pos _ _) (u i) 2]
  have t := sum_le_sum (s:=univ) (fun i _ => p i)
  rw [← a.eq (fun z => disp z X ^ 2),sum_add_distrib,← mul_sum,cost_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_ofNat] at t
  unfold totalFive
  linarith only [t,show 0 ≤ ∑ i, disp (L i) X ^ 2 from sum_nonneg fun _ _ => sq_nonneg _,
    sq_nonneg δ]
#print axioms shortSeries
end MIPStar.Connes.Phase3Obstruction.Sundial
