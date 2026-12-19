import Connes.Phase3Obstruction.Quad

/-!
A weighted quadrilateral for the two diagonals of lengths m and m+2
on a unitary orbit. On an orbit of period nineteen, pairing the odd
and even radii yields a discrete Poincaré estimate. The rational
coefficients here approximate ratios of neighboring sine values.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 740000
set_option maxRecDepth 12000
variable {d : ℕ}

theorem weightedQuad (A B C D : CMatrix d) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ r*s) :
    hsNorm (A-D)^2 + hsNorm (B-C)^2 ≤
      hsNorm (A-C)^2 + hsNorm (B-D)^2 + r*hsNorm (A-B)^2 + s*hsNorm (C-D)^2 := by
  have hv (U V : CMatrix d) :
      0 ≤ r * (r * hsNorm U^2) - r * (metric d).dot U V -
        (r * (metric d).dot V U - hsNorm V^2) := by
    have v := (metric d).pos (r • U - V)
    rw [Form.sub,Form.sub',Form.sub',Form.scale,Form.scale',Form.scale,Form.scale',
      metric_self,metric_self] at v
    exact v
  have v := hv (A-B) (C-D)
  have e :
      hsNorm (A-D)^2 + hsNorm (B-C)^2 - hsNorm (A-C)^2 - hsNorm (B-D)^2 =
        (metric d).dot (A-B) (C-D) + (metric d).dot (C-D) (A-B) := by
    simp only [← metric_self, Form.sub,Form.sub']
    ring
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [v,congrArg (r * ·) e,mul_le_mul_of_nonneg_right hs (sq_nonneg (hsNorm (C-D)))]

theorem orbitLink (x : UnitaryMatrix d) (X : CMatrix d) (m : ℕ)
    {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ r*s) :
    2*disp (x^(m+1)) X^2 ≤
      2*disp x X^2 + r*disp (x^m) X^2 + s*disp (x^(m+2)) X^2 := by
  have e (j : ℕ) : hsNorm (act (x^(j+1)) X - act x X) = disp (x^j) X := by
    rw [pow_succ',act_mul,← map_sub,act_norm]
    rfl
  have t : hsNorm (act (x^(m+2)) X - act (x^(m+1)) X) = disp x X := by
    rw [pow_succ,act_mul,← map_sub,act_norm]
    rfl
  have q := weightedQuad (act (x^(m+1)) X) (act x X) (act (x^(m+2)) X) X hr hs
  rw [hsNorm_sub_comm (act x X), hsNorm_sub_comm (act (x^(m+1)) X) (act (x^(m+2)) X),
    t,e (m+1),e m] at q
  unfold disp at q ⊢
  linarith only [q]

theorem orbitMirror (x : UnitaryMatrix d) (X : CMatrix d) (m : ℕ) (hm : m ≤ 19) :
    disp (x^(19-m)) X^2 ≤ 1001/1000*disp (x^m) X^2 + 1001*disp (x^19) X^2 := by
  have eq : x^19*(x^m)⁻¹ = x^(19-m) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [← pow_add,Nat.sub_add_cancel hm]
  have a := disp_mul (x^19) (x^m)⁻¹ X
  rw [eq,disp_inv] at a
  linarith only [pow_le_pow_left₀ (disp_pos _ _) a 2,
    sq_nonneg (disp (x^m) X - 1000*disp (x^19) X)]

#print axioms orbitLink
#print axioms orbitMirror
end MIPStar.Connes.Phase3Obstruction
