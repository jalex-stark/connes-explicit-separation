module

public import Connes.Pulse.Family
public import Connes.Pulse.Rounding

/-! One correction at a level between 1/2 and 3/4. The local recurrence
measures energy in units of 16 so that the correction has the same
relative movement as the weaker channel at unit scale. The
absolute displacement allowance is increased to 2^16 times t. -/

@[expose] public section
namespace MIPStar.Connes.TightCharge

open ThomGame.Analysis
open Pulse (Profile map_le choose_cut profile variance_nonneg round_le)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {c : Channel U β} {t e z w x v : ℝ} {P : CMatrix d}

omit [NeZero d] [NeZero h] in
theorem local_bound (ht : 0 ≤ t) (h : t ≤ e/16) (hz : 0 ≤ z)
    (hz' : z ≤ (1/2)^22*t) (hx : x ≤ 9/8 * 256^2*e + 2^16*t)
    (hv : v ≤ 5/4*x + 10*2^33*z) (h₀ : 0 ≤ v)
    (hw : 0 ≤ w) (hb : w ≤ Real.sqrt (((z+v/2)/(1/4))*z)/(3/4 - 1/2)) :
    16*x ≤ (9/2*1024)^2 * (e/16) ∧ (w/16)^2 ≤ (e/16)*t/20 := by
  have he : 0 ≤ e := by linarith only [ht,h]
  constructor
  · linarith only [hx,h,he]
  have hh := pow_le_pow_left₀ hw hb 2
  rw [div_pow,Real.sq_sqrt (by positivity)] at hh
  have hi : 64*(z+v/2) ≤ (4/5)*2^22*e := by linarith only [hv,hx,h,hz',he]
  have hw' : w^2 ≤ (4/5)*e*t := by
    calc
      _ ≤ _ := hh
      _ = 64*(z+v/2)*z := by ring
      _ ≤ ((4/5)*2^22*e)*((1/2)^22*t) := mul_le_mul hi hz' hz (by positivity)
      _ = _ := by ring
  linarith only [hw']

theorem one (a : Profile c) (hp : IsStarProjection P) (ht : 0 ≤ t)
    (h : t ≤ matrixCoordinateEnergy U P / 16)
    (he : matrixCoordinateEnergy U (c.F P) ≤ (1/2)^22*t)
    (hd : hsNorm (c.F P-P)^2 ≤ 9/8*256^2*matrixCoordinateEnergy U P + 2^16*t) :
    ∃ s ∈ Set.Icc (1/2:ℝ) (3/4),
      hsNorm (matrixSpectralCut (c.F P) s-P)^2 ≤
        (9/2*1024)^2 * (matrixCoordinateEnergy U P / 16) ∧
      (matrixCoordinateEnergy U (matrixSpectralCut (c.F P) s)/16)^2 ≤
        (matrixCoordinateEnergy U P / 16)*t/20 := by
  have hy := c.pos _ hp.nonneg
  have hu := map_le c hp.le_one
  obtain ⟨s,hs,hb⟩ := choose_cut (fun _ : Unit => c.F P)
    (fun _ => hy.isSelfAdjoint.isHermitian) (fun _ => hy) (fun _ => hu) U
    (by norm_num : (0:ℝ) < 1/4) le_rfl (by norm_num : (3:ℝ)/4 ≤ 1 - 1/4) (by norm_num)
  simp only [Fintype.sum_unique] at hb
  have ⟨hm,hw⟩ := local_bound ht h (matrixCoordinateEnergy_nonneg _ _) he hd
    (profile a hp) (variance_nonneg hy hu) (matrixCoordinateEnergy_nonneg _ _) hb
  exact ⟨s,hs,(round_le hy.isSelfAdjoint.isHermitian hp s hs).trans hm,hw⟩

end MIPStar.Connes.TightCharge
