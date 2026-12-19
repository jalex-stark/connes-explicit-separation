import Connes.Phase3Wing.GlazeProject

/-! Transport both projections of a bit in one operation. The two Bob
filters may be unrelated and may discard some outcomes. -/
namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix AltPort Finset Phase3Small
open Shift (start)
open Nine (factor)
open Mux (Meter)
open Duo (Site edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C δ : ℝ}
  {g : Snap T ε} {zG : Gauge g A B C} {r : Orbit.Transfer zG}
  (eff : Beam.Efficient r) (p : Meter Bool d) (q t : Meter Bool k)
include eff

theorem relay (u v : Site) (h : edge u v) (hδ : 0 ≤ δ)
    (z : size (band p q t ((g.p u.1).P u.2*T*(g.q v.1).P v.2)) ≤ δ) :
    size (band (r.left u p) (r.right v q) (r.right v t) r.state) ≤
      201/100 * Beam.price u.1 v.1 u.2 v.2 A B C + 57/20 * δ := by
  have hz : 0 < size (start g) := by linarith only [r.lower]
  have hw : (size (start g))⁻¹ ≤ 201/100 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [r.lower]
  rw [Orbit.Transfer.state,Mux.unit,scale,size,rectHSNorm_smul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size (band (r.left u p) (r.right v q) (r.right v t) (start g)) ≤
      Beam.price u.1 v.1 u.2 v.2 A B C + 283/200*δ := by
    rw [Orbit.Transfer.left,Orbit.Transfer.right,Orbit.Transfer.right,move]
    obtain ⟨c,w⟩ := Beam.site eff u.1 v.1 u.2 v.2 h
    have e := (shift p q t w).bound
    rw [scale,scale,size,size,rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    have l := mul_le_mul Flow.factor_small z (rectHSNorm_nonneg _ _) (by norm_num)
    unfold size at l
    exact e.trans (by linarith only [l])
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by linarith only [hδ])

#print axioms relay
end
end MIPStar.Connes.Phase3Wing.Glaze
