module

public import Mathlib

@[expose] public section

/-!
# Perfect commuting games and finite-dimensional strategies

This file gives the game model and the three statements to compare. It needs only Mathlib.
The separate Solution uses the same definitions and supplies the proofs. Each existential
witness is constructed there as a concrete table. Its winning tuples are outside the statement.

A zero total weight makes the question distribution identically zero. Positive total weight
and nonempty answer sets are required explicitly for the two examples. Hilbert spaces in
the commuting value range over `Type`, with no finite-dimensionality assumption.
-/

open scoped Kronecker ComplexOrder InnerProductSpace
open Matrix

namespace MIPStar

/-- A two-prover one-round nonlocal game with question sets `X`, `Y` and answer sets `A`, `B`. -/
structure Game (X Y A B : Type*) where
  /-- The unnormalised weight of the question pair `(x, y)`. -/
  w : X → Y → ℝ
  w_nonneg : ∀ x y, 0 ≤ w x y
  /-- The referee's predicate: `V x y a b = true` when answers `(a, b)` win on `(x, y)`. -/
  V : X → Y → A → B → Bool

/-- A correlation (behaviour): `p x y a b` is the probability of answers `(a, b)` on questions
`(x, y)`. The type itself imposes no constraint; `Corr.IsProb` (in `Game/Basic.lean`) says the
entries are nonnegative and sum to one for each question pair, and holds for every strategy. -/
abbrev Corr (X Y A B : Type*) := X → Y → A → B → ℝ

section Values

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace Game

/-- The total weight of all question pairs. -/
def total (G : Game X Y A B) : ℝ := ∑ x, ∑ y, G.w x y

/-- The question distribution: weights divided by the total weight. -/
noncomputable def μ (G : Game X Y A B) (x : X) (y : Y) : ℝ := G.w x y / G.total

/-- The winning probability of the correlation `p` in the game `G`. It lies in `[0, 1]` when `p`
satisfies `Corr.IsProb`. -/
noncomputable def winProb (G : Game X Y A B) (p : Corr X Y A B) : ℝ :=
  ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, if G.V x y a b then p x y a b else 0

end Game

/-- A POVM on `ℂ^ι` with outcomes in `A`. -/
structure POVM (A : Type*) [Fintype A] (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The POVM element of outcome `a`. -/
  E : A → Matrix ι ι ℂ
  posSemidef : ∀ a, (E a).PosSemidef
  sum_eq_one : ∑ a, E a = 1

/-- A finite-dimensional tensor-product strategy: a unit vector `ψ ∈ ℂ^ιA ⊗ ℂ^ιB`, a POVM on
`ℂ^ιA` for each of Alice's questions and a POVM on `ℂ^ιB` for each of Bob's. -/
structure QStrategy (X Y A B : Type*) [Fintype A] [Fintype B]
    (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] where
  /-- The shared state, as a vector indexed by the product basis. -/
  ψ : ιA × ιB → ℂ
  norm_ψ : star ψ ⬝ᵥ ψ = 1
  /-- Alice's POVM for each question. -/
  alice : X → POVM A ιA
  /-- Bob's POVM for each question. -/
  bob : Y → POVM B ιB

/-- The correlation of a tensor-product strategy: `p x y a b = ⟨ψ| A^x_a ⊗ B^y_b |ψ⟩`. -/
noncomputable def QStrategy.corr {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) : Corr X Y A B :=
  fun x y a b => (star S.ψ ⬝ᵥ (((S.alice x).E a ⊗ₖ (S.bob y).E b) *ᵥ S.ψ)).re

namespace Game

/-- The entangled value `ω*(G)`: the supremum of the winning probability over all
finite-dimensional tensor-product strategies. -/
noncomputable def qValue (G : Game X Y A B) : ℝ :=
  sSup {v | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
    (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB), G.winProb S.corr = v}

end Game

/-- A commuting-operator strategy on the Hilbert space `H`: a unit vector, a POVM of bounded
operators for each question of each prover, with every operator of Alice commuting with every
operator of Bob. -/
structure CoStrategy (X Y A B : Type*) [Fintype A] [Fintype B]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The state. -/
  ψ : H
  norm_ψ : ‖ψ‖ = 1
  /-- Alice's POVM elements. -/
  alice : X → A → H →L[ℂ] H
  /-- Bob's POVM elements. -/
  bob : Y → B → H →L[ℂ] H
  alice_pos : ∀ x a, (alice x a).IsPositive
  bob_pos : ∀ y b, (bob y b).IsPositive
  alice_sum : ∀ x, ∑ a, alice x a = 1
  bob_sum : ∀ y, ∑ b, bob y b = 1
  comm : ∀ x y a b, alice x a * bob y b = bob y b * alice x a

/-- The correlation of a commuting-operator strategy: `p x y a b = ⟨ψ, A^x_a B^y_b ψ⟩`. -/
noncomputable def CoStrategy.corr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : CoStrategy X Y A B H) : Corr X Y A B :=
  fun x y a b => (⟪S.ψ, S.alice x a (S.bob y b S.ψ)⟫_ℂ).re

/-- The commuting-operator value `ω^co(G)`: the supremum of the winning probability over all
commuting-operator strategies, on any Hilbert space. -/
noncomputable def Game.coValue (G : Game X Y A B) : ℝ :=
  sSup {v | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : CoStrategy X Y A B H), G.winProb S.corr = v}

end Values

/-! ### Finite descriptions of games -/

/-- A finite description of a nonlocal game. Questions are `x < nX`, `y < nY`, answers are
`a < nA`, `b < nB`. The weight of `(x, y)` is the sum of the third components of the entries
`(x, y, k)` of `weights`. The answers `(a, b)` win on `(x, y)` when `(x, y, a, b)` is in `wins`. -/
structure CGame where
  /-- Number of questions to Alice. -/
  nX : ℕ
  /-- Number of questions to Bob. -/
  nY : ℕ
  /-- Number of answers of Alice. -/
  nA : ℕ
  /-- Number of answers of Bob. -/
  nB : ℕ
  /-- Entries `(x, y, k)`: add `k` to the weight of the question pair `(x, y)`. -/
  weights : List (ℕ × ℕ × ℕ)
  /-- The winning tuples `(x, y, a, b)`. -/
  wins : List (ℕ × ℕ × ℕ × ℕ)

namespace CGame

/-- The weight of the question pair `(x, y)`. -/
def weight (C : CGame) (x y : ℕ) : ℕ :=
  ((C.weights.filter fun e => e.1 = x ∧ e.2.1 = y).map fun e => e.2.2).sum

/-- The game described by `C`. -/
def toGame (C : CGame) : Game (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) where
  w x y := C.weight x y
  w_nonneg _ _ := Nat.cast_nonneg _
  V x y a b := decide ((x.1, y.1, a.1, b.1) ∈ C.wins)

/-- The entangled value of the game described by `C`. -/
noncomputable def qValue (C : CGame) : ℝ := C.toGame.qValue

/-- The commuting-operator value of the game described by `C`. -/
noncomputable def coValue (C : CGame) : ℝ := C.toGame.coValue

/-- A finite game description is valid when some in-range question pair has positive weight and
both answer sets are nonempty. -/
def IsValid (C : CGame) : Prop := 0 < C.toGame.total ∧ 0 < C.nA ∧ 0 < C.nB

end CGame

end MIPStar

namespace MIPStar.Connes

/-- The three-question game has nine equally weighted question pairs. Commuting strategies
win with value one, while finite-dimensional tensor-product strategies lose at least
`2⁻⁵⁹⁰` in value. The witness is `Double.First.small`. -/
theorem three_question_separation :
    ∃ G : CGame, G.IsValid ∧ G.nX = 3 ∧ G.nY = 3 ∧ G.nA = 61 ∧ G.nB = 58 ∧
      (∀ x y, G.toGame.w x y = 1) ∧ G.coValue = 1 ∧ G.qValue ≤ 1 - (1 / 2 : ℝ)^590 := by
  sorry

/-- For every game with commuting value one and strictly smaller finite-dimensional value,
each player must receive at least three possible questions. -/
theorem two_questions_do_not_suffice :
    ∀ D : CGame, D.coValue = 1 → D.qValue < 1 → 3 ≤ D.nX ∧ 3 ≤ D.nY := by
  sorry

/-- A second perfect commuting separation has only three and two possible answers
and a finite-dimensional loss of at least `2⁻¹²³⁵`. The witness is `Clip57.game`. -/
theorem small_answer_separation :
    ∃ G : CGame, G.IsValid ∧ G.nX = 150 ∧ G.nY = 86 ∧ G.nA = 3 ∧ G.nB = 2 ∧
      G.coValue = 1 ∧ G.qValue ≤ 1 - (1 / 2 : ℝ)^1235 := by
  sorry

end MIPStar.Connes
