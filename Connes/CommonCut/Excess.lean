import Connes.FaceTest.Integral
import Connes.CommonCut.Probe

/-!
# The excess of a recovered image on a low-rank subspace

The image of every excluded test has either large energy, large
rank, or substantial leakage. The coefficient 3/5 accounts for
the rank gap between the test and the forbidden projections.
The remaining 2/5 pays for both leakage tests together.
-/
namespace MIPStar.Connes.CommonCut

open AltPort Gauge
open FaceTest (integrated)
open Wide (outside outside_proj)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}
variable {a : Route sch U n} {c : Channel U β} {p B O z : CMatrix d}

noncomputable def excess (p B O : CMatrix d) : CMatrix d →ₗ[ℝ] ℝ :=
  (5/2:ℝ) • fee p - (3/2:ℝ) • fee 1 - (2^32:ℝ) • fee B - (16:ℝ) • fee O

theorem excess_apply (p B O z : CMatrix d) :
    excess p B O z = 5/2*(normalizedTrace (p*z)).re - 3/2*(normalizedTrace z).re -
      2^32*(normalizedTrace (B*z)).re - 16*(normalizedTrace (O*z)).re := by
  simp only [excess,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,fee,
    LinearMap.coe_mk,AddHom.coe_mk,one_mul]

end MIPStar.Connes.CommonCut
