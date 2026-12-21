import Connes.Phase3Small.GrainCost
import Deprecated.Connes.Phase3Small.OrbitPeak

/-! Weighted versions of both lift bounds. -/
namespace MIPStar.Connes.Phase3Small.Orbit
open Square Matrix AltPort Finset
open Win (gray)
open Shift (start)
open Nine (size_pull factor)
open Mux (Meter)
open Duo (Site edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C δ : ℝ} {g : Snap T ε} (zG : Gauge g A B C)

namespace Transfer
variable {zG} {U V : Type} [Fintype U] [Fintype V]
variable (r : Transfer zG)
variable (p : Meter Bool d) (q : Meter Bool k)

/-- A pair of rejected off-diagonal blocks of size at most δ suffices. -/
theorem priced (u v : Site) (h : edge u v) (a : Bool) (hδ : 0 ≤ δ)
    (z : ∀ b c : Bool, b ≠ c →
      size (p.P b * ((g.p u.1).P u.2*T*(g.q v.1).P v.2) * q.P c) ≤ δ) :
    Square.Close (201/100 * price u.1 v.1 v.2 A B C + 41/10*δ) ((r.left u p).P a*r.state) (r.state*(r.right v q).P a) := by
  have hz : 0 < size (start g) := by linarith only [r.lower]
  have hw : (size (start g))⁻¹ ≤ 201/100 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [r.lower]
  rw [Square.Close,state,Mux.unit,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,size,
    rectHSNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size ((r.left u p).P a * start g - start g * (r.right v q).P a) ≤
      price u.1 v.1 v.2 A B C + 283/200*(283/200*δ) := by
    rw [left,right,bit_pull]
    obtain ⟨c,t⟩ := r.moves.site u.1 v.1 u.2 v.2 h
    have e := (bit_shift p q a t).bound
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      ← smul_sub,← smul_sub,size,size,rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    have y := Phase3Gap.paired p q _ a hδ (z a (!a) (by cases a <;> decide))
      (z (!a) a (by cases a <;> decide))
    have l := mul_le_mul Flow.factor_small y (rectHSNorm_nonneg _ _) (by norm_num)
    unfold size at l
    exact e.trans (by linarith only [l])
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by
    linarith only [hδ])

end Transfer

end
end MIPStar.Connes.Phase3Small.Orbit
