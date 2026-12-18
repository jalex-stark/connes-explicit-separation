module

public import Connes.Ease.Locate

@[expose] public section
/-! The completion from Move.Widen at the coarser tolerances. Enlarging the domain
by zero columns has no extra cost in the intertwining estimate. -/
namespace MIPStar.Connes.Ease

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d m h : ℕ}

theorem widen_range (Y : Matrix (Fin m) (Fin d) ℂ) :
    (Y * (inclusion d)ᴴ) * (Y * (inclusion d)ᴴ)ᴴ = Y * Yᴴ := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Y,
    inclusion_iso,Matrix.mul_one]

theorem widen_pi {Y : Matrix (Fin m) (Fin d) ℂ} (hy : IsStarProjection (Yᴴ * Y)) :
    IsStarProjection ((Y * (inclusion d)ᴴ)ᴴ * (Y * (inclusion d)ᴴ)) := by
  let V := Y * (inclusion d)ᴴ
  have h0 : IsStarProjection (Vᴴᴴ * Vᴴ) := by
    rw [conjTranspose_conjTranspose,widen_range]
    exact matrixPartialIsometry_final_projection hy
  simpa only [conjTranspose_conjTranspose] using matrixPartialIsometry_final_projection h0

theorem widen_energy (r : ℕ) (U : Fin h → UnitaryMatrix d) (W : Fin h → UnitaryMatrix m)
    (Y : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r (fun i => pad d (U i)) W (Y * (inclusion d)ᴴ) =
    matrixIntertwiningEnergy r U W Y := by
  unfold matrixIntertwiningEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc Y _,pad_left,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul,
    rectHSNorm_mul_frame_adjoint _ (inclusion_iso _)]

theorem pad_append (U : Fin h → UnitaryMatrix d) :
    Fin.append (fun i => pad d (U i)) (fun i => pad d (U i)) =
    fun j => pad d (Fin.append U U j) := by
  refine funext (Fin.addCases (fun _ => ?_) fun _ => ?_) <;>
    simp only [Fin.append_left,Fin.append_right]

/-- The completed intertwiner has its final projection in D, and initial
projection of small codimension in the shared ambient space. -/
theorem prepare [NeZero d] [NeZero m] [NeZero h]
    (U : Fin h → UnitaryMatrix d) {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} (hD : Refine.Recovered (h := h) d W D)
    {Y : Matrix (Fin m) (Fin d) ℂ} (hy : IsStarProjection (Yᴴ * Y))
    (hc : matrixTraceReal d (1 - Yᴴ*Y) ≤ (1/2)^54)
    (hi : matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2)^124) :
    ∃ Z : Matrix (Fin m) (Fin (size d)) ℂ, IsStarProjection (Zᴴ*Z) ∧ Z*Zᴴ ∈ D ∧
      matrixIntertwiningEnergy (size d)
        (Fin.append (fun i => pad d (U i)) (fun i => pad d (U i))) W Z ≤ (1/2)^88 ∧
      matrixTraceReal (size d) (1-Zᴴ*Z) ≤ (1/2)^51 := by
  obtain ⟨e,he,hep,hq,ht⟩ := locate hD hy hi
  rw [abs_le,matrixTraceReal_mul_comm d Y Yᴴ] at ht
  have ht1 := matrixTraceReal_mono d hy.le_one
  rw [Move.trace_one] at ht1
  have hr := fit hep (d := d) (by linarith only [ht.2,ht1])
  obtain ⟨Z,hz,hzf,hzy⟩ := Move.complete d (widen_pi hy) hep hr
  rw [widen_range] at hzy
  refine ⟨Z,hz,hzf.symm ▸ he,?_,?_⟩
  · rw [pad_append]
    apply (shrink_energy _ _ _).trans
    have h := matrixIntertwiningEnergy_perturb_le d
      (fun j => pad d (Fin.append U U j)) W Z (Y * (inclusion d)ᴴ)
    rw [widen_energy] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
      (mul_le_mul_of_nonneg_left (hzy.trans hq) (by norm_num))).trans (by
        rw [show 124 = 62*2 from rfl,pow_mul]
        norm_num))
  · apply (shrink_trace (matrixTraceReal_nonneg d hz.one_sub.nonneg)).trans
    rw [matrixTraceReal_sub,matrixTraceReal_mul_comm d Zᴴ Z,hzf]
    rw [matrixTraceReal_sub,Move.trace_one] at hc
    linarith only [trace_pad d,ht.1,hc]

#print axioms prepare

end
end MIPStar.Connes.Ease
