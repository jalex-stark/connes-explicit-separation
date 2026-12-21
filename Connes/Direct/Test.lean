import Connes.Direct.Parameters
import Connes.Direct.Signed
import Connes.TerminalRegular

/-!
# Direct estimate for a central sign and a generator

Test the entire conjugate in the first algebra. Before correction of
the generator the inclusion cost is bounded by one distance term.
The sign acts last and adds twice its generator displacement.
-/
namespace MIPStar.Connes.Direct

open Crown AltPort ConnesALT ConnesRound ConnesSeven Matrix
open Terminal (Profile)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {p : Profile} {d h : ℕ} {U : Fin h → UnitaryMatrix d}
    {H : Fin 5 → UnitaryMatrix d} {G V : Fin 9 → UnitaryMatrix d}
    {A D : StarSubalgebra ℂ (CMatrix d)} {X : CMatrix d} {s : ℝ}

variable (hp : Admissible p)
include hp

theorem price_pos : 0 < p.price := div_pos hp.factor (by norm_num)

theorem single [NeZero h] (a : Terminal.Regular p U A) (hx : X ∈ A)
    (hn : matrixOpNorm X ≤ 1) (i : Fin h) (k : ℝ) (hk : 0 ≤ k)
    (hw : 4 * (h : ℝ) ≤ k^2) : disp (U i) X ≤ k*p.energy := by
  apply (sq_le_sq₀ (disp_pos _ _) (mul_nonneg hk hp.energy.le)).mp
  rw [mul_pow]
  exact (cost_single U X i).trans
    (mul_le_mul hw (Real.sqrt_le_iff.mp (a.energy _ hx hn)).2 (cost_pos _ _) (sq_nonneg _))

theorem to_alg [NeZero h] (a : Terminal.Regular p U A) (hn : matrixOpNorm X ≤ 1)
    (ha : ∀ i, disp (U i) X ≤ s) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (X-Y) ≤ p.price*s + p.distance := by
  obtain ⟨Y,hY,g,k⟩ := a.distance _ hn
  unfold Profile.price
  exact ⟨Y,hY,g,by
    linarith only [k,mul_le_mul_of_nonneg_left (cost_sup U X ha) hp.factor.le]⟩

theorem low (v : Terminal.Regular p G D) (hx : X ∈ D) (hn : matrixOpNorm X ≤ 1)
    (j : Fin 9) : disp (G j) X ≤ 6*p.energy :=
  single hp v hx hn j 6 (by norm_num) (by norm_num)

theorem edit [NeZero d] (v : Terminal.Regular p G D) :
    ∃ V : Fin 9 → UnitaryMatrix d, (∀ j, ∀ Z ∈ D, (V j).val*Z = Z*(V j).val) ∧
      ∀ j, Near (12*p.energy) (G j)⁻¹ (V j) := by
  have f (j) := Block.correct D (G j)⁻¹ (e := 6*p.energy)
    (mul_nonneg (by norm_num) hp.energy.le) (by
      intro x hx
      rw [sq_comm,disp_inv]
      exact pow_le_pow_left₀ (disp_pos _ _) (low hp v hx (matrixOpNorm_unitary_le _) j) _)
  choose V hz hm using f
  rw [show (12:ℝ)*p.energy = 2*(6*p.energy) by ring]
  exact ⟨V,hz,fun j => Near.of_sq (by linarith only [hp.energy]) (hm j)⟩

end
end MIPStar.Connes.Direct
