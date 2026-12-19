import Connes.Phase3Small.Flow

/-! A normalized transport interface with direct bit measurements. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort
open Win (sign colsign gray)
open Wide (lo hi jump backjump ne locate band holds band_sum phase sign_rule)
open Nine (round_left round_right times factor modulus)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Snap T ε)

open Mux (Meter mass)
open Shift (start)
open Nine (size_pull)
open Duo (Site edge)
open Finset

/-- The crossing comparison is precisely equality of two coarse labels. -/
theorem pick_obs {A : Type} [Fintype A] (p : Meter A d) (f : A → I)
    (u : Bits) (s : Bool) :
    (p.obs f).pick (fun a => decide (u a = s)) = ((p.post f).post u).P s := by
  change (∑ i, bit (decide (u i = s)) • (p.post f).P i) = (p.post f).bunch u s
  apply sum_congr rfl
  intro i _
  by_cases h : u i = s <;> simp [bit,h]

namespace Flow
theorem total : ∑ a, size (g.atC (gray a))^2 = size T^2 := by
  let p : Meter I d :=
    let a := g.p 0
    ⟨a.P,a.ok.adj,a.ok.idem,a.ok.orth,a.ok.total⟩
  let q : Meter I k :=
    let a := g.q 0
    ⟨a.P,a.ok.adj,a.ok.idem,a.ok.orth,a.ok.total⟩
  let b := q.post (fun _ => ())
  have e : b.P () = 1 := by
    simpa only [Fintype.sum_unique] using b.ok.total
  have t := mass p b T
  simp only [Fintype.sum_unique,e,Matrix.mul_one] at t
  simpa only [Snap.atC,Obs.E,gray_gray,p] using t

theorem origin (ht : size T = 1) (he : 5000*ε ≤ 1) :
    499/1000 ≤ size (start g) := by
  have h := sum_le_sum (s:=univ) fun a _ =>
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (g.size_le (gray a)) 2
  rw [total,ht,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have t : 1/2 ≤ size (g.atC 0) + 5*ε := by
    have hn : 0 ≤ size (g.atC 0) := rectHSNorm_nonneg _ _
    have hp := g.pos
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    norm_num at h
    linarith
  exact show 499/1000 ≤ size (g.atC 0) by linarith

#print axioms origin
end Flow
variable {δ : ℝ} {g : Snap T ε} {A B : Type} [Fintype A] [Fintype B]

structure FastLift (g : Snap T ε) where
  moves : Flow.Moves g
  lower : 499/1000 ≤ size (start g)

namespace FastLift
variable (r : FastLift g)
def state (_ : FastLift g) := Mux.unit (start g)
def left (u : Site) (p : Meter A d) := Nine.pull p (r.moves.left u.1 u.2)
def right (v : Site) (q : Meter B k) := Nine.pull q (r.moves.right v.1 v.2)⁻¹

theorem norm : size r.state = 1 := Mux.unit_size (by linarith only [r.lower])

theorem send (u v : Site) (h : edge u v)
    (p : Meter A d) (q : Meter B k) (a : A) (b : B) (hδ : 0 ≤ δ)
    (z : size (p.P a * ((g.p u.1).P u.2*T*(g.q v.1).P v.2) * q.P b) ≤ δ) :
    size ((r.left u p).P a * r.state * (r.right v q).P b) ≤ 127*ε + 3*δ := by
  have h0 := r.lower
  have hz : 0 < size (start g) := by linarith
  have hw : (size (start g))⁻¹ ≤ 201/100 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith
  rw [state,Mux.unit,Matrix.mul_smul,Matrix.smul_mul,size,rectHSNorm_smul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size ((r.left u p).P a * start g * (r.right v q).P b) ≤ 63*ε + 283/200*δ := by
    rw [left,right,size_pull]
    obtain ⟨c,t⟩ := r.moves.route u.1 v.1 u.2 v.2 h
    have e := ((t.lproj (p.proj a)).rproj (q.proj b)).bound
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,size,size,
      rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    unfold size at z
    apply e.trans
    have y := mul_le_mul Flow.factor_small z (rectHSNorm_nonneg _ _) (by norm_num)
    linarith only [y]
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by linarith only [hδ,g.pos])

#print axioms send

end FastLift

theorem fast_exists (g : Snap T ε) (ht : size T = 1) (he : 5000*ε ≤ 1) :
    Nonempty (FastLift g) := by
  obtain ⟨m⟩ := Flow.available g
  exact ⟨⟨m,Flow.origin g ht he⟩⟩

#print axioms pick_obs
#print axioms fast_exists

end
end MIPStar.Connes.Phase3Small
