import Connes.Phase3Wing.RayBill
import Connes.Phase3Wing.LanternCapture

/-! Normalize after all first-square moves. -/
namespace MIPStar.Connes.Phase3Wing.Ray
open Square Matrix AltPort Finset Phase3Small
open Lantern (Fine)
open Win (gray)
open Phase3Small.Shift (start)
open Nine (size_pull factor)
open Mux (Meter)
open Duo (Site edge)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C δ : ℝ} {g : Snap T ε}
    (G : Gauge g A B C) (peak : Sector.Peak G.ρ)

structure Transfer (G : Gauge g A B C) (peak : Sector.Peak G.ρ) where
  moves : Route G peak
  ok : Fine G
  lower : 49999/100000 ≤ size (start g)

theorem transfer_exists (ok : Fine G) (ht : size T = 1) (he : 100000*A ≤ 1) :
    Nonempty (Transfer G peak) := by
  obtain ⟨m⟩ := route G peak ok
  refine ⟨⟨m,ok,?_⟩⟩
  have h := sum_le_sum (s:=univ) fun a _ =>
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (G.size_le (gray a)) 2
  rw [Phase3Small.Flow.total,ht,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have t : 1/2 ≤ size (g.atC 0) + A := by
    have hn : 0 ≤ size (g.atC 0) := rectHSNorm_nonneg _ _
    have hp := G.a
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    norm_num at h
    linarith
  exact show 49999/100000 ≤ size (g.atC 0) by linarith


namespace Transfer
variable {G peak} {U V : Type} [Fintype U] [Fintype V]
variable (r : Transfer G peak)
def state (_ : Transfer G peak) := Mux.unit (start g)
def left (u : Site) (p : Meter U d) := Nine.pull p (r.moves.left u.1 u.2)
def right (v : Site) (q : Meter V k) := Nine.pull q (r.moves.right v.1 v.2)⁻¹

theorem norm : size r.state = 1 := Mux.unit_size (by linarith only [r.lower])

theorem send (u v : Site) (h : edge u v)
    (p : Meter U d) (q : Meter V k) (a : U) (b : V) (hδ : 0 ≤ δ)
    (z : size (p.P a * ((g.p u.1).P u.2*T*(g.q v.1).P v.2) * q.P b) ≤ δ) :
    size ((r.left u p).P a * r.state * (r.right v q).P b) ≤ 2001/1000 * price G peak u.1 v.1 u.2 v.2 + 3*δ := by
  have h0 := r.lower
  have hz : 0 < size (start g) := by linarith
  have hw : (size (start g))⁻¹ ≤ 2001/1000 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith
  rw [state,Mux.unit,Matrix.mul_smul,Matrix.smul_mul,size,rectHSNorm_smul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size ((r.left u p).P a * start g * (r.right v q).P b) ≤ price G peak u.1 v.1 u.2 v.2 + 283/200*δ := by
    rw [left,right,size_pull]
    obtain ⟨c,t⟩ := site r.ok r.moves u.1 v.1 u.2 v.2 h
    have e := ((t.lproj (p.proj a)).rproj (q.proj b)).bound
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,size,size,
      rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    unfold size at z
    apply e.trans
    have y := mul_le_mul Phase3Small.Flow.factor_small z (rectHSNorm_nonneg _ _) (by norm_num)
    linarith only [y]
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by linarith only [hδ])

#print axioms send
variable (p : Meter Bool d) (q : Meter Bool k)

/-- A pair of rejected off-diagonal blocks of size at most δ suffices. -/
theorem priced (u v : Site) (h : edge u v) (a : Bool) (hδ : 0 ≤ δ)
    (z : ∀ b c : Bool, b ≠ c →
      size (p.P b * ((g.p u.1).P u.2*T*(g.q v.1).P v.2) * q.P c) ≤ δ) :
    Square.Close (2001/1000 * price G peak u.1 v.1 u.2 v.2 + 41/10*δ) ((r.left u p).P a*r.state) (r.state*(r.right v q).P a) := by
  have hz : 0 < size (start g) := by linarith only [r.lower]
  have hw : (size (start g))⁻¹ ≤ 2001/1000 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith only [r.lower]
  rw [Square.Close,state,Mux.unit,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,size,
    rectHSNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size ((r.left u p).P a * start g - start g * (r.right v q).P a) ≤
      price G peak u.1 v.1 u.2 v.2 + 283/200*(283/200*δ) := by
    rw [left,right,bit_pull]
    obtain ⟨c,t⟩ := site r.ok r.moves u.1 v.1 u.2 v.2 h
    have e := (bit_shift p q a t).bound
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
      ← smul_sub,← smul_sub,size,size,rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    have y := Phase3Gap.paired p q _ a hδ (z a (!a) (by cases a <;> decide))
      (z (!a) a (by cases a <;> decide))
    have l := mul_le_mul Phase3Small.Flow.factor_small y (rectHSNorm_nonneg _ _) (by norm_num)
    unfold size at l
    exact e.trans (by linarith only [l])
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by
    linarith only [hδ])

#print axioms priced
end Transfer
end
end MIPStar.Connes.Phase3Wing.Ray
