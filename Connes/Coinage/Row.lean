module

public import Connes.Coinage.Lyapunov
public import Connes.Coinage.Threshold

@[expose] public section
/-! The marker is common to every cut. Its contribution to the sum
appears as the symmetric product of a single matrix with the row. -/
namespace MIPStar.Connes.Coinage
open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n : ℕ} {S B Q : CMatrix d} {w : ℝ}

theorem pairing (hs : 0 ≤ S) (hu : S ≤ 1) (hq : IsStarProjection Q) :
    S*Q + Q*S ≤ S+Q := by
  have h := star_mul_self_nonneg (S-Q)
  rw [star_sub,hs.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq,
    sub_mul,mul_sub,mul_sub,hq.isIdempotentElem.eq] at h
  have ha : S*S-(S*Q)-(Q*S-Q) = S*S+Q-(S*Q+Q*S) := by abel
  rw [ha,sub_nonneg] at h
  exact h.trans (add_le_add (FineCut.contract_square hs hu) le_rfl)

theorem row (hs : 0 ≤ S) (hu : S ≤ 1) (hb : 0 ≤ B) (w : ℝ) :
    let Q := low (1-S+B) w
    (1-2*w) • Q + B*Q + Q*B ≤ S := by
  let Q := low (1-S+B) w
  have h : 0 ≤ 1-S+B := add_nonneg (sub_nonneg.mpr hu) hb
  have h₁ : (1-S+B)*Q ≤ w • Q := low_mul h w
  have h₂ : Q*(1-S+B) ≤ w • Q := mul_low h w
  have h₃ : S*Q + Q*S ≤ S+Q := pairing hs hu (proj h w)
  have he : S - ((1-2*w) • Q + B*Q + Q*B) =
      (w • Q-(1-S+B)*Q)+(w • Q-Q*(1-S+B))+(S+Q-(S*Q+Q*S)) := by
    simp only [add_mul,mul_add,sub_mul,mul_sub,mul_one,one_mul]
    module
  exact sub_nonneg.mp (he.symm ▸ add_nonneg (add_nonneg (sub_nonneg.mpr h₁)
    (sub_nonneg.mpr h₂)) (sub_nonneg.mpr h₃))

theorem rows [NeZero d] {t r : ℝ} {S : Fin n → CMatrix d}
    (hs : ∀ i, 0 ≤ S i) (hu : ∀ i, S i ≤ 1) (hb : 0 ≤ B)
    (ha : 0 < 1-2*w) (ht : 0 ≤ t) (hr : r ≤ (1-2*w)*t) (hl : ∑ i, S i ≤ r • (1:CMatrix d)) :
    ∑ i, low (1 - S i + B) w ≤ t • (1:CMatrix d) := by
  have h := (Finset.sum_le_sum fun i _ => row (hs i) (hu i) hb w).trans hl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.smul_sum,←Finset.mul_sum,
    ←Finset.sum_mul] at h
  refine order (Finset.sum_nonneg ?_) hb ha ht hr h
  exact fun i _ => (proj (add_nonneg (sub_nonneg.mpr (hu i)) hb) w).nonneg

end
end MIPStar.Connes.Coinage
