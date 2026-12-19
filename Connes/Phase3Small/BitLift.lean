import Connes.Phase3Small.Capture

/-! Pass an entire sign comparison through a lift. The difference of
the two projections keeps exactly the two off-diagonal blocks. Its norm
as a map on the matrix state is at most one. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort
open Mux (Meter)
open Nine (pull size_pull factor)
open Shift (start)
open Duo (Site edge)
open Phase3Gap (split_norm)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ ε : ℝ} {g : Snap T ε}
  (p : Meter Bool d) (q : Meter Bool k)

theorem bit_le (X : Rect d k) (a : Bool) :
    size (p.P a*X - X*q.P a) ≤ size X := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [split_norm,← Mux.mass p q X]
  simp only [Fintype.sum_bool]
  cases a <;> simp only [Bool.not_true,Bool.not_false] <;>
    linarith only [sq_nonneg (size (p.P true*X*q.P true)),sq_nonneg (size (p.P false*X*q.P false))]

theorem bit_shift {X Y : Rect d k} (a : Bool) (h : Square.Close ε X Y) :
    Square.Close ε (p.P a*X - X*q.P a) (p.P a*Y - Y*q.P a) := by
  rw [Square.Close,sub_sub_sub_comm,← Matrix.mul_sub,← Matrix.sub_mul]
  exact (bit_le p q _ a).trans h

theorem bit_pull (S : Rect d k) (u : U d) (v : U k) (a : Bool) :
    size ((pull p u).P a*S - S*(pull q v⁻¹).P a) =
      size (p.P a*(u.val*S*v.val) - (u.val*S*v.val)*q.P a) := by
  apply (sq_eq_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [split_norm,split_norm,size_pull,size_pull]

namespace FastLift
variable (r : FastLift g)

/-- A pair of rejected off-diagonal blocks of size at most δ suffices. -/
theorem relay (u v : Site) (h : edge u v) (a : Bool) (hδ : 0 ≤ δ)
    (z : ∀ b c : Bool, b ≠ c →
      size (p.P b * ((g.p u.1).P u.2*T*(g.q v.1).P v.2) * q.P c) ≤ δ) :
    Square.Close (127*ε + 5*δ) ((r.left u p).P a*r.state) (r.state*(r.right v q).P a) := by
  have hz : 0 < size (start g) := by linarith only [r.lower]
  have hw : (size (start g))⁻¹ ≤ 201/100 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [r.lower]
  rw [Square.Close,state,Mux.unit,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,size,
    rectHSNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size ((r.left u p).P a * start g - start g * (r.right v q).P a) ≤
      63*ε + 283/200*(283/200*δ) := by
    rw [left,right,bit_pull]
    obtain ⟨c,t⟩ := r.moves.route u.1 v.1 u.2 v.2 h
    have e := (bit_shift p q a t).bound
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      ← smul_sub,← smul_sub,size,size,rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    have y := Phase3Gap.paired p q _ a hδ (z a (!a) (by cases a <;> decide))
      (z (!a) a (by cases a <;> decide))
    have l := mul_le_mul Flow.factor_small y (rectHSNorm_nonneg _ _) (by norm_num)
    unfold size at l
    exact e.trans (by linarith only [l])
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by
    linarith only [hδ,g.pos])

#print axioms relay
end FastLift
end
end MIPStar.Connes.Phase3Small
