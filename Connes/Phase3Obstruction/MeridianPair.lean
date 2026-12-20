import Connes.Phase3Obstruction.MeridianError

/-! Apply the eight-vector inequality at inverse letters. The
middle point TS equals STR exactly, as in PrismShape. -/
namespace MIPStar.Connes.Phase3Obstruction.Meridian
open Crown AltPort ConnesSeven
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {q : ℝ} {r s t : UnitaryMatrix d} {X : CMatrix d}
noncomputable section

def offset (s : UnitaryMatrix d) (X : CMatrix d) := act s X-X

theorem triangleCell (a : cell s r X q) (b : cell t r X q) (u : cell s⁻¹ r X q)
    (e : s*t*r = t*s) :
    1000*disp r X^2 + 180*correction (metric d) (offset s X) (offset t X)
      (offset s⁻¹ X) (offset t⁻¹ X) ≤
      3670*disp s X^2+2790*disp t X^2+360*((metric d).dot (offset s X) (offset s⁻¹ X)-
        (metric d).dot (offset t X) (offset t⁻¹ X))+27000000000*q^2 := by
  have h : act t (act s X) = act s (act t (act r X)) := by
    rw [←act_mul,←act_mul s,←act_mul,e]
  have k := geometric (metric d) (act s X-X) (act t X-X) (act r X-X)
    (act s (act r X)-X) (act t (act r X)-X) (act t (act s X)-X)
    (act s⁻¹ X-X) (act t⁻¹ X-X)
  simp only [metric_self,sub_sub_sub_cancel_right] at k
  have ks := disp_inv s X
  have kt := disp_inv t X
  unfold disp at ks kt
  have m := k
    (by rw [←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [ks])
    (by rw [h,←map_sub,act_norm])
    (by rw [kt])
    (by rw [←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [h,←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [←act_norm t (act s X-act t⁻¹ X),map_sub,←act_mul t t⁻¹,mul_inv_cancel]
        change _ = hsNorm (act t (act s X) - (1:CMatrix d)*X*star (1:CMatrix d))^2
        simp)
  have i := Prism.returnPrice r t X
  have j := along u b
  rw [← h] at j
  have l := skew a b
  unfold cell at b
  simp only [act_mul] at b
  unfold offset disp at *
  linarith only [m,i,j,l,b,sq_nonneg (hsNorm (act s X-X)),
    sq_nonneg (hsNorm (act t X-X)),sq_nonneg q]

#print axioms triangleCell
end
end MIPStar.Connes.Phase3Obstruction.Meridian
