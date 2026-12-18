module

public import Connes.LiftCut.Embed
public import Connes.LiftCut.Support

@[expose] public section
/-!
# Locate the polar support in the recovered algebra

Take the trace expectation of the physical left modulus. Use the
truncated inverse inside the algebra to approximate the polar factor
on the chosen final projection. This proof does not estimate the
energy of a discontinuous function of the physical modulus.
-/
namespace MIPStar.Connes.LiftCut

open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

variable {L : Matrix (Fin n) (Fin m) ℂ} {X : Matrix (Fin m) (Fin d) ℂ}
   {M P B : CMatrix n} {u e : ℝ}

theorem approximate (r : ℕ) (hi : Lᴴ*L = 1)
    (he : rectHSNorm r (radius L X - M) ≤ u) (hb : matrixOpNorm B ≤ 1)
    (hp : (4:ℝ) • (B*M) = P) :
    rectHSNorm r (P*phase L X - (4:ℝ) • (B*(L*X))) ≤ 4*u := by
  have hv := Move.small_pi (phase_pi hi X)
  have ht : P*phase L X - (4:ℝ) • (B*(L*X)) =
      (4:ℝ) • (B*((M-radius L X)*phase L X)) := by
    rw [←hp,Matrix.smul_mul,Matrix.sub_mul,radius_phase hi,Matrix.mul_sub,
      Matrix.mul_assoc B M,smul_sub]
  rw [ht,scale,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ((Move.small_op hb).left r).trans
  apply (hv.right r).trans
  rwa [rectHSNorm_sub_comm]

variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    (H : Recovered p d W)

attribute [local instance] Spare.Recovered.pos

def charge (p : Profile) (e : ℝ) := p.factor * (2*e) + p.error

theorem distance (hK : 0 ≤ p.factor) (hx : Move.Small X) (he : 0 ≤ e)
    (hi : matrixIntertwiningEnergy d U W X ≤ e^2) :
    rectHSNorm d (radius H.L X - Block.E H.D (radius H.L X)) ≤ charge p e := by
  letI := H.pos
  obtain ⟨C,hc,_,hl⟩ := H.distance _ (abs_small hx)
  have hs : Real.sqrt (matrixIntertwiningEnergy d W W (matrixRectAbs Xᴴ)) ≤ 2*e := by
    have hm := matrixIntertwiningEnergy_rectAbs_le d W U Xᴴ
    rw [Move.energy_adj] at hm
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hm,hi,sq_nonneg e]⟩
  apply le_trans _ (hl.trans (add_le_add (mul_le_mul_of_nonneg_left hs hK) le_rfl))
  exact le_of_sq_le_sq (Move.best H.D d (radius H.L X) hc) (rectHSNorm_nonneg _ _)

end
end MIPStar.Connes.LiftCut
