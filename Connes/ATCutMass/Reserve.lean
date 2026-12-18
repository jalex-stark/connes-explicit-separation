module

public import Connes.ATCutMass.Coverage
public import Connes.TracePot.Select
public import Connes.RootFlux.Energy
public import Connes.SingleVar.Scale
public import Connes.JointTest.Seed

@[expose] public section
/-!
Adapt SchurCut.Reserve. The ordinary CommonCut certificate still yields the geometric
constraints and the initial deficit. Retain a second, sharper, bound
for the later deficit after a high cut on the smoothed projections.
-/
namespace MIPStar.Connes.ATCutMass
open ThomGame.Analysis
open SingleVar (weighted)
open CommonCut (First Route w w_pos bill bill_pos bill_cost)
open Wide (lam)
open Occupied (W W_pos)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

def Schedule (γ β ν η ρ : ℝ) : Prop :=
  CommonCut.Schedule γ β (192*ν) η ρ ∧
    (65/64*1024^2 * ((32*γ) * (2/lam γ * (5/3*η))) + 65*β^2) + 4100*β ≤ (32*γ)*(4*ν) ∧ γ ≤ 1/512

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν η ρ m q t : ℝ}
variable {sch : CommonCut.Schedule γ β (192*ν) η ρ}
variable {a : Route sch U n} {c : Channel U β} [NeZero d]

theorem root_energy (a : Route sch U n)
    (he : (∑ i, matrixCoordinateEnergy U (a.F i)) ≤ 5/3*η) :
    (∑ i, matrixCoordinateEnergy U (CFC.sqrt (a.D i))) ≤ 2/lam γ * (5/3*η) := by
  have h := RootFlux.energy_bound sch.lam_pos a.extended a.extended_proj U n
  rw [CommonCut.Route.extended,matrixExtendFiniteFamily_sum a.F (matrixCoordinateEnergy U)] at h
  exact h.trans (mul_le_mul_of_nonneg_left he (div_nonneg (by norm_num) sch.lam_pos.le))

def Reserve {c : Channel U β} (s : Aperture.Seed c n γ 3) (ν ρ : ℝ) : Prop :=
  ∀ ⦃m q t : ℝ⦄, 0 < m → t ≤ 1-m → 4*ν+2^26*ρ ≤ w*(m*q) →
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) -
      ∑ i, matrixSpectralCut (c.symm (s.Q i)) t)⁺).re ≤ 19/16*γ+8/5*q

theorem after_cut (b : First a c) (f : Schedule γ β ν η ρ)
    (hF : (∑ i, (normalizedTrace (a.F i)).re) ≤ 160/101)
    (hE : (∑ i, matrixCoordinateEnergy U (a.F i)) ≤ 5/3*η)
    (hm : 0 < m) (ht : t ≤ 1-m)
    (hq : 4*ν+2^26*ρ ≤ w*(m*q)) :
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) -
      ∑ i, matrixSpectralCut (c.symm (b.Q i)) t)⁺).re ≤ 19/16*γ+8/5*q := by
  let s := Real.sqrt (2*γ)
  have hs : 0 < s := Real.sqrt_pos.mpr sch.level
  have hl : s^2 = 2*γ := Real.sq_sqrt sch.level.le
  have hw := weighted c a.positive a.D_sum hs (root_energy a hE)
    (v:=4*ν) (by rw [show (4*s)^2 = 32*γ by linarith only [hl]]; exact f.2.1)
  have he (i : Fin n) :
      w • (1-c.symm (b.Q i)) ≤
        Ramp.twice c (1-matrixSpectralCut (a.D i) (s^2))+c.symm (bill a c) := by
    have h := c.symm_mono (b.omitted hl i)
    rwa [←Complex.coe_smul,map_smul,Complex.coe_smul,map_sub,c.symm_one,map_add] at h
  have hh := UnitBill.payment a.positive a.D_sum hs (c.symm_pos (bill_pos a c))
    ((congrArg Complex.re (c.symm_trace (bill a c))).le.trans (bill_cost a c)) he hw
  have hb : s ≤ 1/16 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [f.2.2]⟩
  refine coverage sch.rad a.positive a.D_sum a.missing hs.le hb hl
    a.proj a.D_rank hF
    (fun i => matrixSpectralCut_isStarProjection (c.symm_pos (b.projQ i).nonneg).isSelfAdjoint.isHermitian t) ?_
  apply le_of_mul_le_mul_left _ hm
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (le_of_mul_le_mul_left (hh.trans hq) w_pos)
  have h := normalizedTrace_mul_re_mono (W_pos (a.D i) s)
    (Refine.missed (c.symm_pos (b.projQ i).nonneg) (c.symm_le_one (b.projQ i).le_one) ht)
  rwa [mul_smul_comm,normalizedTrace_real_smul] at h

end
end MIPStar.Connes.ATCutMass
