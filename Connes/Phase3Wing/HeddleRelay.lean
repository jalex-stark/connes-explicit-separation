import Connes.Phase3Wing.TwillBridge

/-! The map X ↦ PX - XQ is a contraction. Apply it to the replacement
error once, after combining the two rejected directions into a mismatch. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Phase3Small
open Shift (start)
open Mux (Meter)
open Duo (Site edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C δ : ℝ}
  {g : Snap T ε} {zG : Gauge g A B C} (r : Orbit.Transfer zG)
  (p : Meter Bool d) (q : Meter Bool k)

theorem relay (u v : Site) (h : edge u v) (a : Bool) (hδ : 0 ≤ δ)
    (z : Square.Close δ (p.P a*((g.p u.1).P u.2*T*(g.q v.1).P v.2))
      (((g.p u.1).P u.2*T*(g.q v.1).P v.2)*q.P a)) :
    Square.Close (Orbit.drift A B C + 57/20*δ) ((r.left u p).P a*r.state)
      (r.state*(r.right v q).P a) := by
  have hz : 0 < size (start g) := by linarith only [r.lower]
  have hw : (size (start g))⁻¹ ≤ 201/100 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [r.lower]
  rw [Square.Close,Orbit.Transfer.state,Mux.unit,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,size,
    rectHSNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size ((r.left u p).P a * start g - start g * (r.right v q).P a) ≤
      Orbit.cost A B C + 283/200*δ := by
    rw [Orbit.Transfer.left,Orbit.Transfer.right,bit_pull]
    obtain ⟨c,t⟩ := r.moves.route u.1 v.1 u.2 v.2 h
    have e := (bit_shift p q a t).bound
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      ← smul_sub,← smul_sub,size,size,rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    have l := mul_le_mul Flow.factor_small z (rectHSNorm_nonneg _ _) (by norm_num)
    unfold size at l
    exact e.trans (by linarith only [l])
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by
    unfold Orbit.drift; linarith only [hδ])

#print axioms relay
end
end MIPStar.Connes.Phase3Wing.Heddle
