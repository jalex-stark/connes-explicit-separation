import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Interfaces for finite-dimensional subspace inspection. The order on
complex matrices is the positive semidefinite order. All weights are real. -/
noncomputable section
namespace MIPStar.Connes.Dinur.Bridge
open scoped MatrixOrder
open Matrix Finset

variable {ι T Ω A I : Type}

abbrev Op (ι : Type) := Matrix ι ι ℂ

/-- Squared distance as a positive operator on the common input. -/
def gram [Fintype T] (V : Matrix T ι ℂ) : Op ι := Vᴴ * V

/-- One finite output space and one simultaneous choice of factors.
The estimate is on operators before tensoring or testing a shared state. -/
structure Lift [Fintype ι] [DecidableEq ι] (D : T → Op ι) where
  n : ℕ
  V : T → Matrix (Fin n × ι) ι ℂ
  exact_gram : ∀ t, gram (V t) = D t
  shift : ∀ {Ω : Type} [Fintype Ω] (t : T) (u : Ω → T) (p : Ω → ℝ) (a : ℝ),
    (∀ o, 0 ≤ p o) → 0 ≤ a →
    (∑ o, p o • ((D (u o) - D t) * (D (u o) - D t))) ≤ a • (D t - D t * D t) →
    (∑ o, p o • gram (V (u o) - V t)) ≤ a • (1 - D t)

/-- A finite projective measurement. -/
structure Projectors (A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι] where
  E : A → Op ι
  pos : ∀ a, 0 ≤ E a
  sum : ∑ a, E a = 1
  proj : ∀ a, E a * E a = E a

/-- The enlargement is fixed before choosing a refinement or even a factor. -/
structure Dilation (A ι T : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
    [Fintype T] [DecidableEq T] where
  n : ℕ
  W : Matrix (Fin n) T ℂ
  iso : Wᴴ * W = 1
  refine : ∀ (V : Matrix T ι ℂ) (E : A → Op ι), (∀ a, 0 ≤ E a) → (∑ a, E a) = gram V →
    ∃ P : Projectors A (Fin n), ∀ a, (W * V)ᴴ * P.E a * (W * V) = E a

/-- First and second inclusion moments, allowing a flag-dependent support
for the original weights and null outcomes in the sampling distribution. -/
structure Design [Fintype Ω] [Fintype I] [DecidableEq I]
    (p : Ω → ℝ) (r : I → ℝ) (m : Ω → I → ℝ) (a : ℝ) : Prop where
  pos : ∀ o, 0 ≤ p o
  total : ∑ o, p o = 1
  base : ∀ i, 0 ≤ r i
  base_total : ∑ i, r i = 1
  cond : ∀ o i, 0 ≤ m o i
  cond_total : ∀ o, ∑ i, m o i = 1
  first : ∀ i, (∑ o, p o * m o i) = r i
  second : ∀ i j, (∑ o, p o * (m o i * m o j)) =
    a * (if i = j then r i else 0) + (1 - a) * (r i * r j)
  nn : 0 ≤ a

def mix [Fintype I] (r : I → ℝ) (E : I → Op ι) : Op ι := ∑ i, r i • E i

end MIPStar.Connes.Dinur.Bridge
