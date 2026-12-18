module

public import Connes.Pulse.Profile
public import Connes.Refine.Scaled

/-! Apply the sign estimates at the stronger smoothness coefficient,
then rescale as in FineCut.Envelope. -/

@[expose] public section
namespace MIPStar.Connes.Pulse

open ThomGame.Analysis Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {c : Channel U β} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem distance (a : Profile c) (X : ι → CMatrix d) (hp : ∀ i, 0 ≤ X i)
    (hu : (∑ i, X i) ≤ 1) :
    (∑ i, hsNorm (X i - c.F (X i))^2) ≤
      9/8 * 256^2 * (∑ i, matrixCoordinateEnergy U (X i)) + 9 * β^2 := by
  have hd := (SmoothCover.smooth_effects U c.F a.sharp X hp hu).2
  have hk : (Real.sqrt ((1/2 : ℝ)^16))⁻¹ = 256 := by
    rw [show (1/2 : ℝ)^16 = (1/256)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hk] at hd
  have he := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => matrixCoordinateEnergy_nonneg U (X i)))
  linarith only [(Real.sqrt_le_iff.mp hd).2, he,
    sq_nonneg (256 * Real.sqrt (∑ i, matrixCoordinateEnergy U (X i)) - 8*β)]

theorem scaled (a : Profile c) (Q : ι → CMatrix d) (hp : ∀ i, 0 ≤ Q i)
    {r : ℝ} (hr : 0 < r) (hq : (∑ i, Q i) ≤ r • (1 : CMatrix d)) :
    (∑ i, hsNorm (c.F (Q i) - Q i)^2) ≤
      9/8 * 256^2 * (∑ i, matrixCoordinateEnergy U (Q i)) + 9*(r*β)^2 := by
  let X := fun i => r⁻¹ • Q i
  have hX : (∑ i, X i) ≤ 1 := by
    have ht := smul_le_smul_of_nonneg_left hq (inv_nonneg.mpr hr.le)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, Finset.smul_sum] at ht
    exact ht
  have hpos (i : ι) : 0 ≤ X i := smul_nonneg (inv_nonneg.mpr hr.le) (hp i)
  have hd := distance a X hpos hX
  have hf (i : ι) : c.F (X i) = r⁻¹ • c.F (Q i) := by
    unfold X
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hh (i : ι) : hsNorm (X i - c.F (X i)) =
      r⁻¹ * hsNorm (c.F (Q i) - Q i) := by
    rw [hsNorm_sub_comm, hf]
    unfold X
    rw [← smul_sub, hsNorm_real_smul, abs_of_pos (inv_pos.mpr hr)]
  simp only [hh, X, energy_scale U (inv_pos.mpr hr), mul_pow, ← Finset.mul_sum] at hd
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hr))
  refine hd.trans_eq ?_
  field_simp

end MIPStar.Connes.Pulse
