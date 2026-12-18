module

public import Connes.Inset.Estimate

@[expose] public section
/-!
# Rotate the test before projecting

An actual central sign s from the previous comparison commutes with
the corrected generator V. Apply the forward regularity bound directly
to s z s*. The reverse estimate on the resulting contraction uses (V s)*
and hence removes the sign exactly. This eliminates a second use of
the distance bound and the separate near-inclusion step.
-/
namespace MIPStar.Connes.Inset

open Crown ThomGame.Analysis ConnesALT ConnesRound ConnesSeven Matrix
open WordPush (word reach Inputs)
open Terminal (Profile Regular)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {p : Profile} {d : ℕ} [NeZero d] {H : Fin 5 → UnitaryMatrix d}
    {G : Fin 9 → UnitaryMatrix d} {A D : StarSubalgebra ℂ (CMatrix d)} {a L : ℝ}

theorem project (F : Block.Frame A) (w : UnitaryMatrix d) (ha : 0 ≤ a)
    (hf : F.D w.valᴴ ≤ a^2) (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (act w⁻¹ X - Y) ≤ 2*a := by
  have hu := Block.unit_adj w.prop
  refine ⟨Block.E A (act w⁻¹ X),Block.E_mem A _,
    Block.E_contract A ((act_op _ _).le.trans hn),hs_le_iff.mpr ⟨?_,by positivity⟩⟩
  have h : q (act w⁻¹ X - Block.E A (act w⁻¹ X)) ≤ 4 * F.D w.valᴴ := F.err_le hu hx hn
  linarith only [h,hf]

end
end MIPStar.Connes.Inset
