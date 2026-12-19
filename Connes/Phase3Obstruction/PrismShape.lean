import Connes.Phase3Obstruction.PrismSquare

/-!
For inverse letters S,T put R equal to the inverse commutator
of the original pair. Then S T R = T S exactly. Only the actions
of S R versus R S and of T R versus R T require charges.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open Crown AltPort ConnesSeven
set_option maxHeartbeats 990000
set_option maxRecDepth 12000
variable {d : ℕ}

theorem returnPrice (r s : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (act r X - act s (act r X))^2 ≤
      26/25*disp s X^2 + 26*hsNorm (act s (act r X)-act r (act s X))^2 := by
  have h := triangle (act r X) (act r (act s X)) (act s (act r X))
  rw [←map_sub,act_norm,hsNorm_sub_comm X,hsNorm_sub_comm (act r (act s X))] at h
  unfold disp
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) h 2,
    sq_nonneg (hsNorm (act s X-X) - 25*hsNorm (act s (act r X)-act r (act s X)))]

theorem shape (r s t : UnitaryMatrix d) (X : CMatrix d) (e : s*t*r = t*s) :
    disp r X^2 ≤ 369/100*(disp s X^2+disp t X^2) +
      36*hsNorm (act (s*r) X-act (r*s) X)^2 +
      58*hsNorm (act (t*r) X-act (r*t) X)^2 := by
  have h : act t (act s X) = act s (act t (act r X)) := by
    rw [←act_mul,←act_mul s,←act_mul,e]
  have k := geometric (metric d) (act r X-X) (act t X-X) (act t (act r X)-X)
    (act s X-X) (act s (act r X)-X) (act t (act s X)-X)
  simp only [metric_self,sub_sub_sub_cancel_right] at k
  have a := k
    (by rw [←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [←map_sub,act_norm])
    (by rw [←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [h,←map_sub,act_norm,hsNorm_sub_comm])
    (by rw [h,←map_sub,act_norm])
  have m := returnPrice r s X
  have n := returnPrice r t X
  unfold disp at m n ⊢
  simp only [act_mul]
  linarith only [a,m,n,sq_nonneg (hsNorm (act s X-X)),sq_nonneg (hsNorm (act t X-X)),
    sq_nonneg (hsNorm (act s (act r X)-act r (act s X))),
    sq_nonneg (hsNorm (act t (act r X)-act r (act t X)))]

theorem central (x y : UnitaryMatrix d) (X : CMatrix d) :
    disp (ck x y) X^2 ≤ 369/100*(disp x X^2+disp y X^2) +
      36*hsNorm (act (x⁻¹*(ck x y)⁻¹) X-act ((ck x y)⁻¹*x⁻¹) X)^2 +
      58*hsNorm (act (y⁻¹*(ck x y)⁻¹) X-act ((ck x y)⁻¹*y⁻¹) X)^2 := by
  have t := shape (ck x y)⁻¹ x⁻¹ y⁻¹ X (by unfold ck; group)
  rwa [disp_inv,disp_inv,disp_inv] at t

#print axioms central
end MIPStar.Connes.Phase3Obstruction.Prism
