import Connes.Phase3Obstruction.SundialShift

/-! Specialize RayRows and RayBounds at the lower gap cost. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open ConnesSeven AltPort Crown Crown.Base Weighted Accel Heat
open Ray (Regular)
variable {d : ℕ} {B : Base d} {δ q : ℝ}
set_option maxHeartbeats 850000

theorem other {S : Six d} (g : S.Strong (36*δ)) (hc : Near δ (S.r^3) 1) (lam ρ c : ℝ)
    (hl : lam + ρ^2 ≤ 269/24000) (hf : 641/2 ≤ ρ * c) :
    FiniteMatrixWeakGap S.shears lam ((c*δ)^2) := by
  let A : Base d := ⟨1,S.r,S.t,1⟩
  have a : A.Inputs (36*δ) := by
    refine ⟨?_,g.cycle,?_,?_,?_,?_,?_,?_,?_,g.tp,g.up,g.qp,?_,?_,?_,?_,?_⟩ <;>
      simp only [Base.b,Base.c,Base.z,Base.d1,Base.e,A,ad,ck,
        one_pow,inv_one,one_mul,mul_one,mul_inv_cancel] <;>
      exact (Near.refl _).mono g.cycle.pos
  rw [show S.shears = A.shears by rfl]
  exact Ember.gap _ hc.pos (Ray.oriented a hc) _ ρ _ hl hf

variable {S : Six d}

theorem coarse (g : Regular S δ) (hδ : 1024*δ ≤ q) :
    Shift S.shears (16/25*q) := by
  have h := g.strong
  rw [show 9/2*δ = 36*(δ/8) by ring] at h
  have t := other h g.cycle (1/136) (31/500) 5200 (by norm_num) (by norm_num)
  intro X hx
  rw [cost_egy]
  exact (t X hx).trans (add_le_add le_rfl (pow_le_pow_left₀
    (by have := g.oa.pos; positivity) (by linarith only [hδ,g.oa.pos]) 2))

theorem fast (g : Regular S δ) (hδ : 1024*δ ≤ q) :
    Flint.Shift S.shears q := by
  have h := g.strong
  rw [show 9/2*δ = 36*(δ/8) by ring] at h
  have t := other h g.cycle (1/106) (1/25) 8192 (by norm_num) (by norm_num)
  intro X hx
  rw [cost_egy]
  exact (t X hx).trans (add_le_add le_rfl (pow_le_pow_left₀
    (by have := g.oa.pos; positivity) (by linarith only [hδ]) 2))

#print axioms coarse
#print axioms fast
end MIPStar.Connes.Phase3Obstruction.Sundial
