import Connes.Phase3Obstruction.FlintShift

/-! Specialize RayRows and RayBounds at the shorter heat rates. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open ConnesSeven AltPort Crown Crown.Base Weighted Accel Heat
open Ray (Regular)
variable {d : ℕ} {B : Base d} {δ q : ℝ}
set_option maxHeartbeats 850000

theorem first (g : B.Inputs (36*δ)) (hc : Near δ (B.r^3) 1) :
    FiniteMatrixWeakGap B.shears (1/106) ((4/5*32768*δ)^2) :=
  Ray.gap _ hc.pos (Ray.oriented g hc) _ (21/500) _ (by norm_num) (by norm_num)

theorem other {S : Six d} (g : S.Strong (36*δ)) (hc : Near δ (S.r^3) 1) :
    FiniteMatrixWeakGap S.shears (1/106) ((4/5*32768*δ)^2) := by
  let A : Base d := ⟨1,S.r,S.t,1⟩
  have a : A.Inputs (36*δ) := by
    refine ⟨?_,g.cycle,?_,?_,?_,?_,?_,?_,?_,g.tp,g.up,g.qp,?_,?_,?_,?_,?_⟩ <;>
      simp only [Base.b,Base.c,Base.z,Base.d1,Base.e,A,ad,ck,
        one_pow,inv_one,one_mul,mul_one,mul_inv_cancel] <;>
      exact (Near.refl _).mono g.cycle.pos
  rw [show S.shears = A.shears by rfl]
  exact first a hc

variable {S : Six d}

theorem lamp [NeZero d] (g : Regular S δ) : Steep.Bound S.powers (2^10*δ) :=
  gapMean S.H S.powers (SixGap.markov_powers S) g.orders g.bridges
    (Oriented.targets (a := S.a) (b := S.b) g.cyc g.cd g.oc)

theorem shear (g : Regular S δ) :
    FiniteMatrixWeakGap S.shears (1/106) ((4/5*(4096*δ))^2) := by
  have h := g.strong
  rw [show 9/2*δ = 36*(δ/8) by ring] at h
  simpa only [show 4/5*32768*(δ/8) = 4/5*(4096*δ) by ring] using other h g.cycle

#print axioms lamp
#print axioms shear
end MIPStar.Connes.Phase3Obstruction.Flint
