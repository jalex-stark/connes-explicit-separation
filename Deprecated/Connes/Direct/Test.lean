import Connes.Direct.Test
import Deprecated.Connes.Direct.Parameters
import Deprecated.Connes.Direct.Signed
import Deprecated.Connes.TerminalRegular

/-! Declarations formerly in `Connes.Direct.Test` that no main theorem uses. -/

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

theorem nested_pos : 0 < p.nested := by
  have := price_pos hp
  have := hp.energy
  have := hp.distance
  unfold Profile.nested
  positivity

theorem frame_pos : 0 < frame p := by
  have := price_pos hp
  have := hp.energy
  have := hp.distance
  unfold frame
  positivity

theorem test (v : Terminal.Regular p G D) (e : ∀ j, Near (12*p.energy) (G j)⁻¹ (V j))
    (X : CMatrix d) (hn : matrixOpNorm X ≤ 1)
    (hw : ∀ j, q (bracket (V j).val X) ≤ 12*(frame p)^2) :
    ∃ Y ∈ D, q (X-Y) ≤ (trial p)^2 := by
  have hd (j) : disp (G j) X ≤ 7/2*frame p + 24*p.energy := by
    have t := hw j
    rw [sq_comm] at t
    have hs : disp (V j) X ≤ 7/2 * frame p :=
      (sq_le_sq₀ (disp_pos _ _) (mul_nonneg (by norm_num) (frame_pos hp).le)).mp
        (by linarith only [t,sq_nonneg (frame p)])
    rw [← disp_inv]
    linarith only [hs,(e j).disp hn]
  obtain ⟨Y,hY,_,m⟩ := to_alg hp v hn hd
  exact ⟨Y,hY,(hs_le_iff.mp m).1⟩

end
end MIPStar.Connes.Direct
