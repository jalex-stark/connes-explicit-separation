import Connes.GapFormal.RampOperator

/-! costramp.tex and costcharge.tex eq:capoperators. The square of the
average costs at most the pinching of the original square. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)

/-- The square of a mean is bounded by the mean square for Hermitian inputs (eq:capoperators). -/
lemma mean_contraction (p : Draw A) (Y : A → Op ι) (g : ∀ a, 0 ≤ Y a) :
    (mix p.w Y)^2 ≤ mix p.w (fun a => Y a ^ 2) := by
  simpa only [pow_two,Matrix.mul_one] using
    mean_sandwich (1 : Op ι) p Y (fun a => (g a).posSemidef.isHermitian.eq) zero_le_one

/-- Bound the square of the total cutoff by the average of individual squares (eq:capoperators). -/
lemma total_contraction (u : ℝ) :
    (total S h u)^2 ≤ mix (Pts).w (fun x => mix (S.lines x).w
      (fun l => (test h (S.P x l) u)^2)) := by
  exact (mean_contraction (Pts) (fun x => atPoint S h x u) fun x =>
    mix_nn (S.lines x).pos _ fun l => cut_nn _ u).trans
    (m_mono _ fun x => mean_contraction (S.lines x) (fun l => test h (S.P x l) u)
      (fun l => cut_nn _ u))

/-- Compare the squares under a positive trace weight (eq:capoperators). -/
lemma price_contraction {P : Op ι} (p : 0 ≤ P) (u : ℝ) :
    tr (P*(total S h u)^2) ≤ (Pts).E (fun x => (S.lines x).E
      (fun l => tr (P*(test h (S.P x l) u)^2))) := by
  simpa only [← m_left,mixed_trace] using bound_right (total_contraction S h u) p

variable {Q : Grid} (b : Fits Q (spectra S h))
include b

/-- Bound the integrated price using the pinching of the original square (eq:capoperators). -/
lemma integrated_price {P : Op ι} (p : 0 ≤ P) :
    Q.avg (fun u => tr (P*(total S h u)^2)) ≤ 74/69 * tr (P*D S (X^2)) := by
  refine (Q.mono (price_contraction S h p)).trans ?_
  simp only [Grid.draw,D,← m_left,mixed_trace,← Draw.scale]
  apply Draw.mono
  intro x
  apply Draw.mono
  intro l
  rw [test,trace_pair _ (test_fits S h b x l)]
  exact mul_le_mul_of_nonneg_left (bound_right
    (sub_nonneg.mp (defect_pos (S.P x l) X h.posSemidef.isHermitian.eq)) p) (by norm_num)

/-- Transfer the integrated price to the propagated charge by trace symmetry (eq:capoperators). -/
lemma charge {K : Op ι} (p : 0 ≤ K) :
    β^2/(2*θ)*Q.avg (fun u => tr (priceOp S K*(total S h u)^2)) ≤
       (coeff/θ)*tr (K*tau S (X^2)) := by
  have e := mul_le_mul_of_nonneg_left (integrated_price S h b (price_pos S p))
    (show 0 ≤ β^2/(2*θ) by norm_num [β,θ])
  refine e.trans_eq ?_
  rw [priceOp,Matrix.smul_mul,tr_smul,geo_trace,tau]
  unfold coeff t β θ
  ring

#print axioms charge
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
