module

public import Connes.Aperture.Probe
public import Connes.Ramp.Stage
public import Connes.Radius.Coverage

@[expose] public section
/-! Keep the Ramp pullback while tracking a half-identity target. -/
namespace MIPStar.Connes.HalfStack

open ThomGame.Analysis
open Ramp (growth growth_bound missing twice defect movement)
open Refine (Channel)
open Aperture (Seed)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e : ℝ}
variable {c : Channel U β} {s : Seed c n γ ν}

structure Stage (s : Seed c n γ ν) (j : ℕ) (a e : ℝ) where
  P : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (P i)
  mass : ∀ i, (normalizedTrace (P i)).re ≤ growth j * (normalizedTrace (s.Q i)).re
  bound : (∑ i, P i) ≤ (growth j * (9/16*γ⁻¹)) • (1 : CMatrix d)
  energy : (∑ i, matrixCoordinateEnergy U (P i)) ≤ e
  coverage : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, P i : CMatrix d)⁺).re ≤ missing j * γ
  back : Fin n → (CMatrix d →ₗ[ℂ] CMatrix d)
  positive : ∀ i {X}, 0 ≤ X → 0 ≤ back i X
  inside : ∀ i {X}, X ≤ 1 → back i X ≤ s.Q i
  trace : ∀ i {X}, 0 ≤ X → (normalizedTrace (back i X)).re ≤ (normalizedTrace X).re
  pair : ∀ i {X p}, IsStarProjection p → 0 ≤ X → X ≤ P i →
    (normalizedTrace X).re ≤ (normalizedTrace p).re →
    (normalizedTrace (twice c p * X)).re - a * (normalizedTrace p).re -
      (j:ℝ) * (hsNorm p * defect c p) ≤ (normalizedTrace (p * c.symm (back i X))).re

namespace Stage

variable (r : Stage s j a e)

theorem total (hj : j ≤ 7) : (∑ i, (normalizedTrace (r.P i)).re) ≤ 3 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => r.mass i
  rw [← Finset.mul_sum] at hh
  refine hh.trans ?_
  exact (mul_le_mul (growth_bound hj) s.mass
    (Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp
      (normalizedTrace_nonneg _ (s.proj i).nonneg)).1) (by norm_num)).trans (by norm_num)

theorem row (hj : j ≤ 7) (hg : 0 < γ) : (∑ i, r.P i) ≤ γ⁻¹ • (1 : CMatrix d) := by
  refine r.bound.trans (smul_le_smul_of_nonneg_right ?_ zero_le_one)
  rw [←mul_assoc]
  apply mul_le_of_le_one_left (inv_nonneg.mpr hg.le)
  linarith only [growth_bound hj]

theorem distance [NeZero d] (hj : j ≤ 7) (hg : 0 < γ) :
    (∑ i, hsNorm (c.F (r.P i)-r.P i)^2) ≤ movement γ β e :=
  (FineCut.map_bounds c r.P (fun i => (r.proj i).nonneg)
    (inv_pos.mpr hg) (r.row hj hg)).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left r.energy (by norm_num)) le_rfl)

end Stage

end MIPStar.Connes.HalfStack
