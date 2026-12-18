module

public import Connes.NineRead
public import Connes.DuoRules
public import Connes.SquarePrecision
public import Connes.WideRoute
public import Connes.MuxExtract

@[expose] public section
/-! DOUBLE §1. A reusable transport estimate. The projections may
include other tests, already intersected before this move. -/
namespace MIPStar.Connes.Double
open Square Matrix ThomGame.Analysis
open Nine (start factor_norm read_pull size_pull)
open Duo (Site edge)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε δ : ℝ} {g : Magic T ε}
    {A B : Type} [Fintype A] [Fintype B]

structure Lift (g : Magic T ε) where
  moves : Wide.Moves g
  lower : 3/8 ≤ size (start g)

namespace Lift
variable (r : Lift g)
def state (_ : Lift g) := Mux.unit (start g)
def left (u : Site) (p : Meter A d) := Nine.pull p (r.moves.left u.1 u.2)
def right (v : Site) (q : Meter B k) := Nine.pull q (r.moves.right v.1 v.2)⁻¹

theorem norm : size r.state = 1 := Mux.unit_size (by linarith only [r.lower])

theorem send (u v : Site) (h : edge u v)
    (p : Meter A d) (q : Meter B k) (a : A) (b : B) (hδ : 0 ≤ δ)
    (z : size (p.P a * ((g.p u.1).P u.2*T*(g.q v.1).P v.2) * q.P b) ≤ δ) :
    size ((r.left u p).P a * r.state * (r.right v q).P b) ≤ 920*ε + 6*δ := by
  have h0 := r.lower
  have hz : 0 < size (start g) := by linarith
  have hw : (size (start g))⁻¹ ≤ 8/3 := by
    rw [inv_le_iff_one_le_mul₀ hz]
    linarith
  rw [state,Mux.unit,Matrix.mul_smul,Matrix.smul_mul,size,rectHSNorm_smul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  have hb : size ((r.left u p).P a * start g * (r.right v q).P b) ≤ 345*ε + 2*δ := by
    rw [left,right,size_pull]
    obtain ⟨c,t⟩ := r.moves.route u.1 v.1 u.2 v.2 h
    have e := ((t.lproj (p.proj a)).rproj (q.proj b)).bound
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,size,size,
      rectHSNorm_smul,rectHSNorm_smul,pm_norm,one_mul] at e
    unfold size at z
    apply e.trans
    have y := mul_le_mul factor_norm z (rectHSNorm_nonneg _ _) (by norm_num)
    linarith only [y]
  exact (mul_le_mul hw hb (rectHSNorm_nonneg _ _) (by norm_num)).trans (by linarith only [hδ])

#print axioms send
end Lift
end
end MIPStar.Connes.Double
