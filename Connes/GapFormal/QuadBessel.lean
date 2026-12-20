import Connes.GapFormal.QuadProject

/-! costpower.tex eq:quadratic. Bound the squared projections before lifting. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {O I X ι : Type} [Fintype O] [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype ι] [DecidableEq ι] {p : Draw I} {z : O → I → X}
local notation "UX" => Draw.uniform X

namespace Letters
variable (h : Letters p z) (S : I → Op ι)


/-- Bound the sum of conditional squares by the original second moment (eq:quadratic). -/
theorem bessel (e : mix p.w S = 0) (s : ∀ i, (S i)ᴴ = S i) :
    h.bill S ≤ mix p.w (fun i => S i*S i) := by
  have t (i) : (h.total S i)ᴴ = h.total S i := by
    unfold total seen
    rw [conjTranspose_sum]
    exact sum_congr rfl fun _ _ => m_herm _ _ s
  have a (i) : 0 ≤ (S i-h.total S i)*(S i-h.total S i) := by
    simpa only [conjTranspose_sub,s,t] using
      (posSemidef_conjTranspose_mul_self (S i-h.total S i)).nonneg
  have b := mix_nn p.pos _ a
  simp only [sub_mul,mul_sub,m_sub,h.diag S e,h.left,h.right,sub_self,sub_zero] at b
  exact sub_nonneg.mp b

/-- The first line of the Bessel bound of sec:qpower. -/
theorem centered (s : ∀ i, 0 ≤ S i) (u : ∀ i, S i ≤ 1) :
    (∑ a, mix (UX).w fun x =>
      (h.seen S a x - mix p.w S) * (h.seen S a x - mix p.w S)) ≤
      mix p.w S - mix p.w S * mix p.w S := by
  let M := mix p.w S
  let T := fun i => S i - M
  have zt : mix p.w T = 0 := by rw [m_sub,m_const,sub_self]
  have st (i) : (T i)ᴴ = T i := by
    rw [conjTranspose_sub,(s i).posSemidef.isHermitian.eq,
      (mix_nn p.pos S s).posSemidef.isHermitian.eq]
  have seenT a x : h.seen T a x = h.seen S a x - M := by
    simp only [seen,T,m_sub,m_const]
  have b := h.bessel T zt st
  simp only [bill,seenT] at b
  refine b.trans ?_
  simp only [T,sub_mul,mul_sub,m_sub,m_right,m_left,m_const,M,sub_self,sub_zero]
  exact sub_le_sub (m_mono p fun i => BridgeFiber.effect_sq_le (s i) (u i)) le_rfl

#print axioms bessel
#print axioms centered
end Letters
end MIPStar.GapFormal.Power
