import Connes.GapFormal.RampRegular

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Both integrands and
their exact relationship to the derivative of the boundary term. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open intervalIntegral
variable (m : Path G Z) {p q : ℝ → ℝ}

/-- Integrand from the soft cutoff in eq:scalederivative. -/
def softSide (m : Path G Z) (f : ℝ → ℝ) (u : ℝ) :=
  volumeWeight u * tr (fc (m.pos u) f)

/-- Integrand from the hard cutoff in eq:scalederivative. -/
def hardSide (m : Path G Z) (q : ℝ → ℝ) (u : ℝ) :=
  volumeWeight u * tr (Z u * fc (m.pos u) q)

/-- The scalar expression obtained from the primitive in eq:scalederivative. -/
def eulerTerm (p q : ℝ → ℝ) := q * id - powerRatio • p

/-- The order of the two matrices can be interchanged inside the trace.
This gives the sign of the difference in eq:scalederivative. -/
lemma slope_sub :
    slope m.pos q p Z = fun u => hardSide m q u - softSide m (eulerTerm p q) u := by
  funext u
  rw [slope,softSide,hardSide,eulerTerm,map_sub,map_mul,map_smul,fc_id,
    Matrix.mul_sub,tr_sub,tr_sub,tr_smul,rotate (Z u)]
  ring

/-- A polynomial derivative evaluated at the averaged soft cutoff is continuous
in eq:scalederivative. -/
lemma poly_test (r : Primitive p q) : Continuous (fun u => fc (m.pos u) q) := by
  induction r with
  | nil => simp only [fc_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons]
    exact (continuous_const.smul (m.cont.pow n)).add ih

/-- Weighted continuity at the endpoints for the primitive in eq:scalederivative. -/
lemma weighted_poly (r : Primitive p q) :
    Continuous (fun u => volumeWeight u * tr (fc (m.pos u) p)) := by
  induction r with
  | nil =>
    simp only [fc_zero,show tr (0:Op ι) = 0 by simp [tr],mul_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons,tr_add,tr_smul,mul_add]
    apply Continuous.add _ ih
    have l := continuous_tr (m.weighted.mul (m.cont.pow n))
    simp_rw [mul_left_comm (volumeWeight _) a,← tr_smul (volumeWeight _),
      pow_succ',← smul_mul_assoc]
    exact continuous_const.mul l

/-- Both polynomial terms of eq:scalederivative are integrable, even when the
hard projections jump. -/
theorem poly_terms (z : Regular Z) (r : Primitive p q) :
    IntervalIntegrable (softSide m (eulerTerm p q)) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m q) MeasureTheory.volume 0 1 := by
  refine ⟨Continuous.intervalIntegrable ?_ 0 1,z _ (poly_test m r)⟩
  have k := continuous_tr ((poly_test m r).mul m.weighted)
  simp only [Pi.mul_apply,Matrix.mul_smul,tr_smul] at k
  unfold softSide eulerTerm
  simp_rw [map_sub,map_mul,map_smul,fc_id,tr_sub,tr_smul,mul_sub,
    mul_left_comm (volumeWeight _) powerRatio]
  exact k.sub ((continuous_const (y := powerRatio)).mul (weighted_poly m r))

/-- Fundamental theorem of calculus for the polynomial case of eq:scalederivative,
with both vanishing boundary terms. -/
theorem poly_identity (z : Regular Z) (r : Primitive p q) :
    (∫ u in (0:ℝ)..1, softSide m (eulerTerm p q) u) =
    (∫ u in (0:ℝ)..1, hardSide m q u) := by
  obtain ⟨l,v⟩ := poly_terms m z r
  have s : IntervalIntegrable (slope m.pos q p Z) MeasureTheory.volume 0 1 := by
    rw [slope_sub m]
    exact v.sub l
  have a := integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (boundary_cont m.pos m.cont m.radial r).continuousOn
    (fun x hx => boundary_diff m.pos Z (m.deriv x hx) hx.1 hx.2 r) s
  rw [boundary_zero,slope_sub m,integral_sub v l] at a
  exact (sub_eq_zero.mp a).symm

#print axioms poly_terms
#print axioms poly_identity
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
