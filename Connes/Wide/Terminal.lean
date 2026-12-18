module

public import Connes.Wide.Candidate
public import Connes.Wide.Schedule
public import Connes.Wide.Plateau
public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface
public import Connes.Aperture.Compare
public import Connes.Refine.Numbers

@[expose] public section
/-! A half cut on the hard domain obeys the extra linear credit
test by construction. Apply the same plateau argument at termination. -/
namespace MIPStar.Connes.Wide

open ThomGame.Analysis
open Survey (product_sq)
open Permit (Allowance)
open Aperture (order_norm compare_lower compare_upper)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {S y : CMatrix d} {β γ η ν ρ : ℝ}

theorem leak_bound (O : CMatrix d) (ho : IsStarProjection O) (hy : IsStarProjection y)
    {q : CMatrix d} (hq : IsStarProjection q) :
    (normalizedTrace (O*q)).re ≤ 17/16*(normalizedTrace (O*y)).re + 17*hsNorm (q-y)^2 := by
  rw [← product_sq ho hq,← product_sq ho hy]
  have hh := hsNorm_add_le (O*y) (O*(q-y))
  rw [show O*y+O*(q-y) = O*q by rw [mul_sub]; abel] at hh
  have ht := hh.trans (add_le_add le_rfl (hsNorm_projection_mul_le ho _))
  have h := pow_le_pow_left₀ (hsNorm_nonneg _) ht 2
  linarith only [h,sq_nonneg (hsNorm (O*y)-16*hsNorm (q-y))]

theorem candidate_of_test [NeZero h] (k : Allowance d ρ) (hy : IsStarProjection y)
    (hp : 0 < (normalizedTrace y).re)
    (hb : (normalizedTrace (k.B*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re)
    (ho : (normalizedTrace (outside S * y)).re ≤ 1/16 * (normalizedTrace y).re)
    (he : matrixCoordinateEnergy U y ≤ (1/2:ℝ)^32 * (normalizedTrace y).re) :
    ∃ q, Candidate U k S q ∧ q.rank ≤ y.rank := by
  obtain ⟨hb,hk⟩ := k.compress y hy hb
  let R := k.R
  have hr : IsStarProjection R := k.proj
  let q := matrixHalfProjection (R * y * R)
  have hq : IsStarProjection q := matrixHalfProjection_isStarProjection _
  have hd : hsNorm (q-y)^2 ≤ 2*(normalizedTrace ((1-R)*y)).re := by
    rw [hsNorm_sub_comm,normalizedTrace_re]
    exact matrixHalfProjection_compression_distance_le d hr hy
  have ht : (normalizedTrace y).re - 2*(normalizedTrace ((1-R)*y)).re ≤ (normalizedTrace q).re := by
    simp only [normalizedTrace_re]
    exact matrixHalfProjection_compression_trace_ge d hr hy
  refine ⟨q,⟨hq,?_,matrixHalfProjection_compression_le hr hy,?_,?_,hk⟩,
    matrixHalfProjection_compression_rank_le hr hy⟩
  · intro hz
    rw [hz] at ht
    have h₀ : (normalizedTrace (0 : CMatrix d)).re = 0 := by simp [normalizedTrace]
    linarith only [hp,ht,hb,h₀]
  · have hc : matrixCoordinateEnergy U q ≤
        2*matrixCoordinateEnergy U y + 2*hsNorm (q-y)^2 :=
      matrixIntertwiningEnergy_perturb_le d U U q y
    linarith only [hc,he,hd,ht,hb,hp]
  · have hh := leak_bound (outside S) (outside_proj S) hy hq
    linarith only [hh,ho,hd,ht,hb,hp]

end MIPStar.Connes.Wide
