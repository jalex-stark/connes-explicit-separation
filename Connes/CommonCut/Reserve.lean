module

public import Connes.CommonCut.First
public import Connes.Aperture.Probe

@[expose] public section
/-! A surviving coverage estimate that depends explicitly on the next
cut width. No variance estimate for the marked projections is needed. -/
namespace MIPStar.Connes.CommonCut
open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ q m t : ℝ} {sch : Schedule γ β ν η ρ}

def Reserve {c : Channel U β} (s : Aperture.Seed c n γ 3) (ν ρ : ℝ) : Prop :=
  ∀ ⦃m q t : ℝ⦄, 0 < m → t ≤ 1-m → 4*ν+2^26*ρ ≤ w*(m*q) →
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) -
      ∑ i, matrixSpectralCut (c.symm (s.Q i)) t)⁺).re ≤ 5/2*γ+5*q

theorem root_small (a : Schedule γ β ν η ρ) : Real.sqrt (2*γ) ≤ 1/8 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [a.small]⟩

namespace First
variable [NeZero d] {a : Route sch U n} {c : Channel U β} (b : First a c)

theorem coverage :
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, b.Q i)⁺).re ≤ 15/2*γ := by
  let s := Real.sqrt (2*γ)
  have hs : 0 < s := Real.sqrt_pos.mpr sch.level
  have hl : s^2 = 2*γ := Real.sq_sqrt sch.level.le
  have hv := UnitBill.immediate c a.positive a.D_sum hs (bill_pos a c) (bill_cost a c)
    (b.omitted hl) (a.root_variance c hs hl) w_pos sch.direct
  refine (Occupied.coverage sch.rad a.positive a.D_sum a.missing hs.le (root_small sch) hl
    a.proj a.D_rank a.mass b.projQ hv).trans_eq ?_
  ring

theorem after_cut (hm : 0 < m) (ht : t ≤ 1-m) (hq : 4*ν+2^26*ρ ≤ w*(m*q)) :
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) -
      ∑ i, matrixSpectralCut (c.symm (b.Q i)) t)⁺).re ≤ 5/2*γ+5*q := by
  let s := Real.sqrt (2*γ)
  have hs : 0 < s := Real.sqrt_pos.mpr sch.level
  have hl : s^2 = 2*γ := Real.sq_sqrt sch.level.le
  have hv := UnitBill.launch c a.positive a.D_sum hs (bill_pos a c) (bill_cost a c)
    (b.omitted hl) (a.root_variance c hs hl) w_pos hm hq b.projQ ht
    (P:=fun i => matrixSpectralCut (c.symm (b.Q i)) t) (fun _ => rfl)
  exact Occupied.coverage sch.rad a.positive a.D_sum a.missing hs.le (root_small sch) hl
    a.proj a.D_rank a.mass
    (fun i => matrixSpectralCut_isStarProjection (c.symm_pos (b.projQ i).nonneg).isSelfAdjoint.isHermitian t) hv

end First
end
end MIPStar.Connes.CommonCut
