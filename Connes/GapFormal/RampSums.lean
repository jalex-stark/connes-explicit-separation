import Connes.GapFormal.RampQuadrature

/-! costscaleprice.tex, sec:scaleprice. Linear operations on the finite quadrature weights. -/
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

namespace Grid
variable (Q : Grid) (f g : ℝ → ℝ)

/-- Quadrature preserves sums (sec:scaleprice). -/
lemma add : Q.avg (fun u => f u + g u) = Q.avg f + Q.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

/-- Quadrature preserves differences (sec:scaleprice). -/
lemma sub : Q.avg (fun u => f u - g u) = Q.avg f - Q.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

/-- A left scalar passes through quadrature (sec:scaleprice). -/
lemma mul (r : ℝ) : Q.avg (fun u => r*f u) = r*Q.avg f := by
  simp only [avg,mul_left_comm r,Finset.mul_sum]

/-- A right scalar passes through quadrature (sec:scaleprice). -/
lemma mul' (r : ℝ) : Q.avg (fun u => f u*r) = Q.avg f*r := by
  simp only [avg,mul_assoc,Finset.sum_mul]

/-- Exchange quadrature and a finite sum (sec:scaleprice). -/
lemma sum (h : ℝ → A → ℝ) :
    Q.avg (fun u => ∑ a, h u a) = ∑ a, Q.avg (fun u => h u a) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]

/-- Exchange quadrature and an expectation (sec:scaleprice). -/
lemma draw (p : Draw A) (h : ℝ → A → ℝ) :
    Q.avg (fun u => p.E (h u)) = p.E (fun a => Q.avg fun u => h u a) := by
  simp only [Draw.E,Q.sum,Q.mul]

/-- Positive quadrature weights preserve order (sec:scaleprice). -/
lemma mono {f g : ℝ → ℝ} (h : ∀ u, f u ≤ g u) : Q.avg f ≤ Q.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (Q.pos i)

/-- Quadrature of a nonnegative function is nonnegative (sec:scaleprice). -/
lemma nonneg {f : ℝ → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ Q.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Q.pos i) (h _)

/-- Pointwise equality suffices for equal quadrature values (sec:scaleprice). -/
lemma cong {f g : ℝ → ℝ} (h : ∀ u, f u = g u) : Q.avg f = Q.avg g := by rw [funext h]

omit [DecidableEq ι] in
/-- Move the trace outside the weighted matrix sum (sec:scaleprice). -/
lemma trace (T : ℝ → Op ι) : Q.avg (fun u => tr (T u)) =
    tr (∑ j, Q.w j • T (Q.node j)) := by simp only [avg,tr_sum,tr_smul]

#print axioms draw
#print axioms trace
end Grid
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
