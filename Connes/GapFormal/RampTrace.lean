import Connes.GapFormal.RampDerivative

/-! Dinur/paper/costscaleprice.tex eq:scalederivative. Trace derivative
for powers of a differentiable path of matrices. -/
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

/-- Real part of trace as a continuous functional (eq:scalederivative). -/
def traceC : Op ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (⟨⟨tr,tr_add⟩,tr_smul⟩ : Op ι →ₗ[ℝ] ℝ)

omit [DecidableEq ι] in
/-- Pass a right derivative through the real trace (eq:scalederivative). -/
lemma trace_d (h : HasDerivWithinAt G V (Ioi u) u) :
    HasDerivWithinAt (fun z => tr (G z)) (tr V) (Ioi u) u :=
  (traceC (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt u h

/-- Cyclicity identifies the terms of the differentiated matrix power under the trace
(eq:scalederivative). -/
lemma trace_cycle_sum (X V : Op ι) (n : ℕ) :
    tr (∑ i ∈ range (n+1), X^(n-i)*V*X^i) = (n+1:ℕ)*tr (X^n*V) := by
  rw [tr_sum]
  calc
    _ = ∑ _i ∈ range (n+1), tr (X^n*V) := by
      apply sum_congr rfl
      intro i hi
      rw [cycle,← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- Differentiate the trace of a matrix power along the path (eq:scalederivative). -/
lemma trace_pow (h : HasDerivWithinAt G V (Ioi u) u) (n : ℕ) :
    HasDerivWithinAt (fun z => tr (G z ^ (n+1)))
      ((n+1:ℕ)*tr (G u ^ n * V)) (Ioi u) u :=
  (trace_d (h.fun_pow' (n+1))).congr_deriv (trace_cycle_sum ..)

#print axioms trace_pow
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
