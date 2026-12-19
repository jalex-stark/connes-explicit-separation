import Connes.Phase3Gap.Point

/-! Divide by the actual Frobenius norm exactly once. -/
namespace MIPStar.Connes.Phase3Gap.Point
open AltPort Crown Weighted ConnesSeven FiveSharp Accel Square Crest
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32768
variable {d k : ℕ} {D : CMatrix d} {B : Base d} {Z : Rect d k}
  {η ε θ : ℝ}

theorem control [NeZero d] {x : U d} {y : U k} (h : Step θ Z Z x y) :
    disp x (weight Z) ≤ 2*(71/100*θ) := by
  rw [disp_eq, hsNorm_sub_comm, weight, smul_mul_assoc, mul_smul_comm, ← smul_sub,scale_raw]
  apply (Cut.weighted_comm Z x y).trans
  have t : Real.sqrt 2 ≤ 142/100 := by rw [Real.sqrt_le_iff]; norm_num
  exact (mul_le_mul t h (rectHSNorm_nonneg _ _) (by norm_num)).trans_eq (by ring)

theorem convert {C : Base k} (ht : size Z = 1) (h : Send B C Z θ)
    (f : Terms B (fun i => AtVec Z ((i:ℝ)*(2*(71/100*θ))))) : Witness θ := by
  letI := Weighted.rows_ne ht
  refine ⟨d,inferInstance,B,weight Z,?_,weight_self Z,weight_unit Z ht⟩
  apply input _ (control h.a) (control h.r) (control h.t) (control h.y)
  apply f.pay
  intro i x y u
  rw [WeightedNear, weight_test,Matrix.sub_mul]
  exact u

theorem normalize {C : Base k} {J : ℕ} (ht : 0 < size Z) (h : Send B C Z ε)
    (f : Terms B (fun j => Bound Z η (j*J)))
    (e : ε ≤ size Z*θ) (g : (J:ℝ)*η ≤ size Z*(2*(71/100*θ))) :
    Witness θ := by
  let a : ℂ := ((size Z)⁻¹ : ℝ)
  have j : ‖a‖ = (size Z)⁻¹ := by
    rw [show a = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  have l : ‖a‖ * ε ≤ θ := by rw [j,inv_mul_le_iff₀ ht]; exact e
  apply convert (B:=B) (C:=C) (Z:=a • Z)
  · rw [show size (a • Z) = ‖a‖ * size Z from rectHSNorm_smul _ _ _,j]
    exact inv_mul_cancel₀ ht.ne'
  · exact ⟨(h.a.scale a).mono l,(h.r.scale a).mono l,(h.t.scale a).mono l,(h.y.scale a).mono l⟩
  · apply f.pay
    intro i x y b
    apply ((show AtVec Z (↑(i*J)*η) x y from b).scale a).mono
    rw [j,inv_mul_le_iff₀ ht,Nat.cast_mul]
    convert mul_le_mul_of_nonneg_left g (Nat.cast_nonneg i) using 1 <;> ring

#print axioms normalize
end
end MIPStar.Connes.Phase3Gap.Point
