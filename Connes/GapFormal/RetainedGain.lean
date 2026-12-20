import Connes.GapFormal.TraceResult

/-! Dinur/paper/costrest.tex, costreuse.tex eq:returnscalar, and
costscaleprice.tex. Polynomial lower comparison for the averaged cutoff. -/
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
open Fee Real
open Bill
namespace Penalty

/-- Excess of the affine slope above one (eq:returnscalar). -/
def gap := β-1
/-- Width of the quadratic branch below zero (eq:returnscalar). -/
def sideFee := 3*z/(2*(1-z)*(1+1/(2*lam)))
/-- Penalty value at the zero breakpoint (eq:returnscalar). -/
def baseFee : ℝ := 181/10000
/-- Coefficient of the penalty deducted on the final branch (eq:returnscalar). -/
def fee := mult/(2*θ)

/-- Quadratic transition from zero to the base penalty (eq:returnscalar). -/
def low (y : ℝ) := baseFee*(1+y/sideFee)^2
/-- Cubic penalty on the middle interval (eq:returnscalar). -/
def mid (y : ℝ) := baseFee+z*y^2/2+(1-z)*y^3/3
/-- Cubic penalty with the upper quadratic deduction (eq:returnscalar). -/
def high (y : ℝ) := mid y-fee*(y-1+keep)^2

/-- The retained penalty Fδ in the variable y = 1 − β + βu (eq:returnscalar). -/
def retained (y : ℝ) : ℝ :=
  if y ≤ -sideFee then 0 else if y ≤ 0 then low y else
  if y ≤ 1-keep then mid y else high y

/-- Affine change from the normalized cutoff to the penalty variable (eq:returnscalar). -/
def affine (x : ℝ) := 1-β+β*x

/-- The average of this quadratic will be the mass gain less 1.23 times the integrated variance
with factor 1−1/t (eq:returnscalar). -/
def quadratic (x : ℝ) :=
  (gain-123/100)*(1-powerRatio)*x + (123/100)*(1-1/t)*x^2

/-- Polynomial pairs P and P' without a constant in P (eq:returnscalar). -/
inductive Primitive : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | nil : Primitive (fun _ => 0) (fun _ => 0)
  | cons (n : ℕ) (c : ℝ) {p q : ℝ → ℝ} (prior : Primitive p q) :
      Primitive (fun x => c*x^(n+1)+p x) (fun x => c*(n+1:ℕ)*x^n+q x)

/-- Sufficient scalar test for an integrated gain, absorbing the quadratic moments into the
derivative before matrix evaluation (eq:returnscalar). -/
structure Certificate (p q : ℝ → ℝ) : Prop where
  poly : Primitive p q
  pos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ q x
  compare : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    x*q x - powerRatio*p x + quadratic x ≤ retained (affine x)

/-- The primitive has no constant term (eq:returnscalar). -/
lemma at_zero {p q : ℝ → ℝ} (h : Primitive p q) : p 0 = 0 := by
  induction h with
  | nil => rfl
  | cons n c _ ih => simp only [zero_pow (Nat.succ_ne_zero _),mul_zero,zero_add,ih]

#print axioms at_zero
end Penalty
end Grove
end MIPStar.GapFormal.ScalePrice
