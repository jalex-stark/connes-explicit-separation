import Connes.Phase3Obstruction.QuadGain

/-! Sharpen the minorExceptional shear coefficient from 9 to 8.1.
The argument uses the coordinate charge in HeatOrbit,
and the orbit decomposition in HeatShear. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {d : ℕ} {L : Fin 5 → UnitaryMatrix d} {Y Z : CMatrix d} {δ : ℝ}

theorem minorException (hδ : 0 ≤ δ) (k : Fin 5)
    (s : disp (L k) Z ≤ 8*speed L Y + 2*δ)
    (h : ∀ i, i ≠ k → disp (L i) Z ≤ disp (L i) Y + 2*δ) :
    speed L Z ≤ 81/10*speed L Y + 5*δ := by
  have hp := speed_pos L Y
  have a := charge (L:=L) (Y:=Y) (Z:=Z) (Equiv.refl _) (δ:=2*δ) (by positivity)
    (fun i => if i = k then (8*speed L Y + 2*δ)^2 else 0) (by
      intro i
      dsimp only
      by_cases b : i = k
      · subst i
        rw [if_pos rfl]
        exact (pow_le_pow_left₀ (disp_pos _ _) s 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      rw [if_neg b,add_zero]
      exact pow_le_pow_left₀ (disp_pos _ _) (h i b) 2)
  simp only [sum_ite_eq',mem_univ,if_true] at a
  apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
  linarith only [a,speed_sq L Y,speed_sq L Z,sq_nonneg δ,sq_nonneg (speed L Y),mul_nonneg hp hδ]

variable {d : ℕ} {B : Six d} {X : CMatrix d} {δ : ℝ} (g : Moves B δ)
include g

theorem minorShear (hx : matrixOpNorm X ≤ 1) :
    speed B.H (act B.t⁻¹ X) ≤ 81/10*speed B.H X + 5*δ := by
  apply minorException g.cycle.pos 3
  · rw [disp_ad]
    change disp (ad B.t B.d1) X ≤ _
    linarith only [g.move.disp hx,
      disp_ck (ck B.c B.a) (ck B.b B.d1) X,disp_ck B.c B.a X,
      disp_ck B.b B.d1 X,Moves.four_sum B X]
  intro i hi
  rw [disp_ad]
  have h : Near δ (ck B.t (B.H i)) 1 := by
    fin_cases i
    · exact g.ta
    · exact g.tb
    · exact g.tc
    · exact (hi rfl).elim
    · exact g.te
  exact (Near.ad_self.mpr (Near.ck_one.mp h)).disp hx

theorem minorOrbit (hx : matrixOpNorm X ≤ 1) (i : Fin 4) :
    speed B.H (act (B.G (Fin.natAdd 5 i))⁻¹ X) ≤ 81/10*speed B.H X + 205*δ := by
  have h := g.cycle.pos
  have z := speed_pos B.H X
  have m (x : UnitaryMatrix d) (Y : CMatrix d) (hy : matrixOpNorm Y ≤ 1) :
      matrixOpNorm (act x Y) ≤ 1 := (act_op _ _).le.trans hy
  fin_cases i
  · exact (g.rotate hx).trans (by linarith)
  · exact (minorShear g hx).trans (by linarith)
  · change speed B.H (act (ad B.r B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,act_mul,act_mul]
    have u := m B.r⁻¹ X hx
    have v := m B.t⁻¹ _ u
    linarith only [g.rotate hx,minorShear g u,g.back v,h]
  · change speed B.H (act (ad B.r⁻¹ B.t)⁻¹ X) ≤ _
    rw [ad,mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,act_mul,act_mul]
    have u := m B.r X hx
    have v := m B.t⁻¹ _ u
    linarith only [g.back hx,minorShear g u,g.rotate v,h]

#print axioms minorOrbit
end MIPStar.Connes.Phase3Obstruction
