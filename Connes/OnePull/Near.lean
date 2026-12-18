module

public import Connes.OnePull.Direction
public import Connes.FoldBack.Plain
public import Connes.Cooling.Loss
public import Connes.Ramp.Round
public import Connes.Climb.Parameters
public import Connes.HalfStack.Stage
public import Connes.Radius.Coverage
public import Connes.Ramp.Stage
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.FineCut.Coarea
public import Connes.GyzInterface
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round

@[expose] public section
/-!
# A single compression

Write M for the sum of the widths. The final projection Q satisfies
(1−2M)Q ≤ FʲJ(P). Test this inequality on X² and apply the unital
Schwarz inequality to J Tʲ. This yields a distance of 2√M.
-/
namespace MIPStar.Connes.OnePull
open ThomGame.Analysis Ramp
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β M m D : ℝ}
variable {c : Channel U β} {X P Q R : CMatrix d}

theorem propagate (hr : IsStarProjection R) (hm : 0 ≤ M) (hs : 1-2*M ≥ 0)
    (hw : 0 ≤ m)
    (ho : (1-2*M) • Q ≤ up c j P) (h : (1-2*m) • R ≤ c.F Q) :
    (1-2*(M+m)) • R ≤ up c (j+1) P := by
  have hl := c.pos _ (sub_nonneg.mpr ho)
  rw [map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul,sub_nonneg] at hl
  have hq := smul_le_smul_of_nonneg_left h hs
  rw [smul_smul] at hq
  exact (smul_le_smul_of_nonneg_right (by nlinarith only [hm,hw]) hr.nonneg).trans
    (hq.trans hl)

theorem loss (hq : IsStarProjection Q) (ho : (1-2*M) • Q ≤ up c j P)
    (hx : 0 ≤ X) (hs : X ≤ Q) :
    (normalizedTrace ((1-P)*down c j X)).re ≤ 2*M*(normalizedTrace X).re := by
  have hh := normalizedTrace_mul_re_mono hx ho
  rw [mul_smul_comm,Survey.supported hq hx hs,normalizedTrace_real_smul,pairing,
    normalizedTrace_mul_comm (down c j X)] at hh
  rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re,(law c j).trace]
  linarith only [hh]

theorem compressed (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (ho : (1-2*M) • Q ≤ up c j P) (hl : 0 ≤ D) (hm : 4*M ≤ D^2)
    (hx : 0 ≤ X) (hs : X ≤ Q) :
    hsNorm (down c j X - back c j P X) ≤ D * hsNorm X := by
  have he := loss hq ho (Charge.square_pos hx)
    ((FineCut.contract_square hx (hs.trans hq.le_one)).trans hs)
  rw [Gauge.square hx.isSelfAdjoint] at he
  have hh := (normalizedTrace_mul_re_mono hp.one_sub.nonneg
    ((law c j).kadison hx.isSelfAdjoint)).trans he
  have ht := Charge.distance hp ((law c j).pos _ hx)
  rw [back_eq]
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg hl (hsNorm_nonneg _))).mp
  rw [mul_pow]
  linarith only [ht,hh,mul_le_mul_of_nonneg_right hm (sq_nonneg (hsNorm X))]

end
end MIPStar.Connes.OnePull
