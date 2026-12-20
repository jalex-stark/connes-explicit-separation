import Connes.GapFormal.RampScan

/-! Matrix moments from the common finite rule in costscaleprice.tex. -/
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

variable {X : Op ι} (a : 0 ≤ X)

variable {Q : Grid}

/-- The operator first moment is a multiple of the input square (sec:scaleprice). -/
lemma first_op (b : Fits Q (eig a)) :
    (∑ j, Q.w j • J a (Q.node j)) = (37/32:ℝ) • X^2 := by
  have l : (∑ j, Q.w j • (fun i => cut (eig a i) (Q.node j))) =
      (37/32:ℝ) • (eig a)^2 := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    exact b.mass i
  unfold J
  simp_rw [← map_smul]
  rw [← map_sum,l,map_smul,map_pow,act_eig]

/-- The operator second moment is a multiple of the input square (sec:scaleprice). -/
lemma second_op (b : Fits Q (eig a)) :
    (∑ j, Q.w j • (J a (Q.node j))^2) = (74/69:ℝ) • X^2 := by
  have l : (∑ j, Q.w j • (fun i => cut (eig a i) (Q.node j))^2) =
      (74/69:ℝ) • (eig a)^2 := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    exact b.square i
  unfold J
  simp_rw [← map_pow,← map_smul]
  rw [← map_sum,l,map_smul,map_pow,act_eig]

/-- Take the trace of the first moment identity (sec:scaleprice). -/
lemma trace_first (b : Fits Q (eig a)) :
    Q.avg (fun u => tr (J a u)) = 37/32 * tr (X^2) := by
  rw [Q.trace,first_op a b,tr_smul]

/-- Take the trace of the second moment identity (sec:scaleprice). -/
lemma trace_second (b : Fits Q (eig a)) :
    Q.avg (fun u => tr ((J a u)^2)) = 74/69 * tr (X^2) := by
  rw [Q.trace,second_op a b,tr_smul]

/-- Pair the operator second moment with a fixed matrix (sec:scaleprice). -/
lemma trace_pair (b : Fits Q (eig a)) (P : Op ι) :
    Q.avg (fun u => tr (P*(J a u)^2)) = 74/69 * tr (P*X^2) := by
  rw [Q.trace]
  simp_rw [← Matrix.mul_smul,← Matrix.mul_sum,second_op a b,Matrix.mul_smul,tr_smul]

#print axioms first_op
#print axioms second_op
#print axioms trace_pair
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
