module

public import Connes.Direct.Parameters

@[expose] public section
/-! Adapted from TerminalMove §2. Move the algebra to a common dimension.
The upper bound on the cost of rounding controls both the trace
available for padding and the motion of the intertwiner. -/
namespace MIPStar.Connes.Direct

open Matrix ThomGame.Analysis
open Terminal (Profile Recovered)
open Relax (size pad inclusion scale_le shrink_energy shrink_trace trace_pad
  widen_range widen_pi widen_energy pad_append)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {p : Profile} (hp : Admissible p) {d h m : ℕ} [NeZero d]
include hp

theorem scaled {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} (H : Recovered (h := h) p d W D) :
    Recovered (h := h) p (size d) W D := by
  constructor
  · intro X hx
    obtain ⟨Z,hz,hzn,hq⟩ := H.distance X hx
    refine ⟨Z,hz,hzn,?_⟩
    rw [Move.scale_norm (d := d) (size d), Move.scale_energy (d := d) (size d),
      Real.sqrt_mul (by positivity)]
    apply (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans
    rw [mul_add,mul_left_comm _ p.factor]
    exact add_le_add le_rfl (mul_le_of_le_one_left hp.error (scale_le d))
  · intro X hx hn
    exact (Real.sqrt_le_sqrt (shrink_energy W W X)).trans (H.energy X hx hn)

theorem fit {e : CMatrix m} (he : IsStarProjection e)
    (h : matrixTraceReal d e ≤ 1+p.rounding) : e.rank ≤ size d := by
  rw [matrixTraceReal_projection_rank d he] at h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hh := (div_le_iff₀ hd).mp (h.trans (add_le_add le_rfl hp.spare))
  unfold size Relax.extra
  by_cases h0 : e.rank ≤ d
  · exact h0.trans (Nat.le_add_right ..)
  have hl : (e.rank-d)*2^43 ≤ d := by
    have hge : d ≤ e.rank := le_of_not_ge h0
    have ht : (((e.rank - d) * 2^43 : ℕ) : ℝ) ≤ (d:ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub hge,Nat.cast_pow,Nat.cast_ofNat]
      linarith only [hh,hd]
    exact_mod_cast ht
  have hs := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^43)).mpr hl
  omega

omit [NeZero d] in
theorem locate [NeZero m] {U : Fin (h+h) → UnitaryMatrix d}
    {W : Fin (h+h) → UnitaryMatrix m} {D : StarSubalgebra ℂ (CMatrix m)}
    (hD : Recovered (h := h) p d W D) {Y : Matrix (Fin m) (Fin d) ℂ}
    (hy : IsStarProjection (Yᴴ * Y)) (hi : matrixIntertwiningEnergy d U W Y ≤ p.cut^2) :
    ∃ e ∈ D, IsStarProjection e ∧ rectHSNorm d (Y*Yᴴ-e)^2 ≤ p.rounding ∧
      |matrixTraceReal d e - matrixTraceReal d (Y*Yᴴ)| ≤ p.rounding := by
  have h := Move.energy_range d U W (Move.small_pi hy)
  have hE : Real.sqrt (matrixIntertwiningEnergy d W W (Y * Yᴴ)) ≤ 2*p.cut :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) hp.cut,
      by linarith only [h,hi]⟩
  obtain ⟨A,ha,_,haq⟩ := hD.distance _ ((Move.small_pi hy).mul (Move.small_pi hy).adj).op
  have hA := haq.trans (add_le_add (mul_le_mul_of_nonneg_left hE hp.factor.le) le_rfl)
  have hab := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hA 2
  obtain ⟨e,he,hep,hq,ht⟩ := Move.round D d (matrixPartialIsometry_final_projection hy) ha
  have k := mul_le_mul_of_nonneg_left hab (show (0:ℝ) ≤ 2 by norm_num)
  exact ⟨e,he,hep,hq.trans k,ht.trans k⟩

theorem prepare [NeZero m] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {W : Fin (h+h) → UnitaryMatrix m} {D : StarSubalgebra ℂ (CMatrix m)}
    (hD : Recovered (h := h) p d W D) {Y : Matrix (Fin m) (Fin d) ℂ}
    (hy : IsStarProjection (Yᴴ * Y)) (hc : matrixTraceReal d (1-Yᴴ*Y) ≤ p.lost)
    (hi : matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ p.cut^2) :
    ∃ Z : Matrix (Fin m) (Fin (size d)) ℂ, IsStarProjection (Zᴴ*Z) ∧ Z*Zᴴ ∈ D ∧
      matrixIntertwiningEnergy (size d)
        (Fin.append (fun i => pad d (U i)) (fun i => pad d (U i))) W Z ≤ p.move^2 ∧
      matrixTraceReal (size d) (1-Zᴴ*Z) ≤ (1/2)^43+p.lost+p.rounding := by
  obtain ⟨e,he,hep,hq,ht⟩ := locate hp hD hy hi
  rw [abs_le,matrixTraceReal_mul_comm d Y Yᴴ] at ht
  have ht1 := matrixTraceReal_mono d hy.le_one
  rw [Move.trace_one] at ht1
  have hr := fit hp hep (d := d) (by linarith only [ht.2,ht1])
  obtain ⟨Z,hz,hzf,hzy⟩ := Move.complete d (widen_pi hy) hep hr
  rw [widen_range] at hzy
  refine ⟨Z,hz,hzf.symm ▸ he,?_,?_⟩
  · rw [pad_append]
    apply (shrink_energy _ _ _).trans
    have h := matrixIntertwiningEnergy_perturb_le d
      (fun j => pad d (Fin.append U U j)) W Z (Y * (inclusion d)ᴴ)
    rw [widen_energy] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
      (mul_le_mul_of_nonneg_left (hzy.trans hq) (by norm_num))).trans hp.joint)
  · apply (shrink_trace (matrixTraceReal_nonneg d hz.one_sub.nonneg)).trans
    rw [matrixTraceReal_sub,matrixTraceReal_mul_comm d Zᴴ Z,hzf]
    rw [matrixTraceReal_sub,Move.trace_one] at hc
    linarith only [trace_pad d,ht.1,hc]

end
end MIPStar.Connes.Direct
