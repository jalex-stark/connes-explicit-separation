module

public import Connes.ATCutPad.Config
public import Connes.HighClip.Locate

@[expose] public section
/-! Complete the polar factor by the one-sided LiftCut estimate. -/
namespace MIPStar.Connes.ATCutPad
open LiftCut (into complete phase_pi charge distance triangle)
open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

open HighClip (locate)

variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    (H : Recovered p d W) {X : Matrix (Fin m) (Fin d) ℂ} {u e : ℝ}

theorem project [NeZero d] {R : CMatrix d} (hR : IsStarProjection R)
    (hsat : matrixRectAbs X*R = R) (hp : Admissible p) (hx : Move.Small X)
    (he : 0 ≤ e) (hi : matrixIntertwiningEnergy d U W X ≤ e^2)
    (hu : 0 < u) (ha : charge p e ≤ u) (hr : (16/15*u)^2 ≤ p.rounding) :
    ∃ Z : Matrix (Fin H.N) (Fin (size d)) ℂ, IsStarProjection (Zᴴ*Z) ∧ Z*Zᴴ ∈ H.D ∧
      matrixTraceReal d R - matrixTraceReal d (Z*Zᴴ) ≤ 16*u ∧
      rectHSNorm d (Z-H.L*(H.Lᴴ*Z)) ≤ 16/15*u ∧
      ∃ B ∈ H.D, matrixOpNorm B ≤ 1 ∧
        rectHSNorm d (Z - ((16/15:ℝ) • (B*(H.L*X)))*(inclusion d)ᴴ) ≤ 32/15*u := by
  letI := H.pos
  obtain ⟨P,hp',hP,hup,hlo,hd,hl,B,hb,hB,hap⟩ := locate H hR hsat hx hu
    ((distance H hp.factor.le hx he hi).trans ha)
  have ht := fit hP (hup.trans (add_le_add le_rfl (hr.trans hp.spare)))
  obtain ⟨Z,hz,hf,hq⟩ := complete d (widen_pi (phase_pi H.iso X)) hP ht
  rw [widen_range] at hq
  refine ⟨Z,hz,hf.symm ▸ hp',by rwa [hf],into d hz hf hl,B,hb,hB,?_⟩
  refine (triangle _ _ _ _).trans ((add_le_add (hq.trans hd) ?_).trans_eq
    (show 16/15*u+16/15*u=32/15*u by ring))
  rw [←Matrix.mul_assoc,←Matrix.sub_mul,rectHSNorm_mul_frame_adjoint _ (inclusion_iso _)]
  exact hap

end
end MIPStar.Connes.ATCutPad
