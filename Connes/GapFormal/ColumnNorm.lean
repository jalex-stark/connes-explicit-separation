import Connes.GapFormal.GroveFactors

/-! Dinur/paper/costdecode.tex and costgrove.tex. Stacking over
a finite label alphabet uses counting measure, without normalization. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Euclidean cost bound for a finite family of real components (sec:label). -/
def Costs (x : A → ℝ) (c : ℝ) := √(∑ a, (x a)^2) ≤ c

namespace Costs
variable {u v w : A → ℝ} {r s t : ℝ}

/-- Stack square roots of nonnegative components using their sum (sec:label). -/
lemma root (e : ∀ a, 0 ≤ u a) : Costs (fun a => √(u a)) (√(∑ a, u a)) := by
  simp only [Costs,sq_sqrt (e _),le_refl]

/-- Bound the stacked norm by an upper bound for total squared cost (sec:label). -/
lemma bound (e : ∀ a, 0 ≤ u a) (h : ∑ a, u a ≤ t) :
    Costs (fun a => √(u a)) (√t) := (root e).trans (sqrt_le_sqrt h)

/-- Add component bounds by the Euclidean triangle inequality (sec:label). -/
lemma plus (e : Costs u r) (f : Costs v s) : Costs (fun a => u a + v a) (r+s) := by
  refine (sum_triangle (fun a => sq_nonneg (u a))
    (fun a => sq_nonneg (v a)) ?_).trans (add_le_add e f)
  intro a
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs]
  exact sq_le_sq.mpr ((abs_add_le _ _).trans (le_abs_self _))

/-- Scale the stacked bound by a nonnegative factor (sec:label). -/
lemma scale (e : Costs u r) (k : 0 ≤ t) : Costs (fun a => t*u a) (t*r) := by
  rw [Costs]
  simp only [mul_pow,← Finset.mul_sum,sqrt_mul (sq_nonneg _),sqrt_sq k]
  exact mul_le_mul_of_nonneg_left e k

/-- A componentwise cover bounds the square root of the total cost (sec:label). -/
lemma cover (e : Costs v r) (g : ∀ a, 0 ≤ w a) (k : ∀ a, √(w a) ≤ v a) :
    √(∑ a, w a) ≤ r := by
  refine le_trans (sqrt_le_sqrt (sum_le_sum fun a _ => ?_)) e
  exact (sq_sqrt (g a)).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) (k a) 2)

end Costs
#print axioms Costs.cover
#print axioms Costs.plus
end Grove
end MIPStar.GapFormal.ScalePrice
