module

public import Mathlib

@[expose] public section
/-!
# Nonlocal games and their values

This file is the trusted base of the project: every headline theorem is stated in terms of the
definitions here, so they are kept short and literal.

* `Game X Y A B`: a two-prover one-round nonlocal game. Questions `x : X`, `y : Y` are drawn with
  probability proportional to the weight `w x y`; the provers answer `a : A`, `b : B`; they win when
  `V x y a b = true`.
* `Game.winProb G p`: the winning probability of a correlation `p x y a b`.
* `Game.cValue`: the classical value `ω(G)` (deterministic strategies).
* `Game.qValue`: the entangled value `ω*(G)`: the supremum over finite-dimensional tensor-product
  strategies (a unit vector in `ℂ^ιA ⊗ ℂ^ιB` and a POVM for each question).
* `Game.coValue`: the commuting-operator value `ω^co(G)`: the supremum over strategies on one
  Hilbert space where Alice's and Bob's POVM elements commute. The Hilbert space ranges over
  `Type`. This loses nothing mathematically: a strategy has the same correlation on the closed
  span of the words in its operators applied to its state, a separable space. That reduction is
  standard and is not proved here.
* `Game.entReq G p`: the least local dimension `d` with which value at least `p` is achieved
  (`⊤` if no finite-dimensional strategy achieves `p`). This is `𝓔(G, p)` of Ji–Natarajan–Vidick–
  Wright–Yuen, up to the standard reduction of a strategy to the support of its state.
* `CGame`: a finite description of a game (natural-number sizes, natural-number weights, a list of
  winning tuples). This is the type computability statements quantify over.

Weights are not required to sum to one. A game whose total weight is zero has every value equal
to zero.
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

/-- The correlation of the deterministic strategy in which Alice answers `f x` and Bob `g y`. -/
noncomputable def detCorr (f : X → A) (g : Y → B) : Corr X Y A B := by
  classical exact fun x y a b => if f x = a ∧ g y = b then 1 else 0

/-- The classical value `ω(G)`: the best winning probability of a deterministic strategy. -/
noncomputable def cValue (G : Game X Y A B) : ℝ :=
  sSup {v | ∃ (f : X → A) (g : Y → B), G.winProb (detCorr f g) = v}

end Game

/-- A POVM on `ℂ^ι` with outcomes in `A`. -/
structure POVM (A : Type*) [Fintype A] (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The POVM element of outcome `a`. -/
  E : A → Matrix ι ι ℂ
  posSemidef : ∀ a, (E a).PosSemidef
  sum_eq_one : ∑ a, E a = 1

/-- A POVM is projective when every element is a projection. -/
def POVM.IsProjective {ι : Type*} [Fintype ι] [DecidableEq ι] (P : POVM A ι) : Prop :=
  ∀ a, P.E a * P.E a = P.E a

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

/-- A strategy is projective when all of its measurements are. -/
def QStrategy.IsProjective {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) : Prop :=
  (∀ x, (S.alice x).IsProjective) ∧ ∀ y, (S.bob y).IsProjective

namespace Game

/-- The winning probabilities of tensor-product strategies whose local dimensions are both at
most `d`. -/
def qWinSet (G : Game X Y A B) (d : ℕ) : Set ℝ :=
  {v | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB) (_ : DecidableEq ιB)
    (S : QStrategy X Y A B ιA ιB),
    Fintype.card ιA ≤ d ∧ Fintype.card ιB ≤ d ∧ G.winProb S.corr = v}

/-- The entangled value `ω*(G)`: the supremum of the winning probability over all
finite-dimensional tensor-product strategies. -/
noncomputable def qValue (G : Game X Y A B) : ℝ :=
  sSup {v | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
    (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB), G.winProb S.corr = v}

/-- The entanglement requirement `𝓔(G, p)`: the least `d` such that some strategy with local
dimensions at most `d` wins with probability at least `p`, and `⊤` if there is none. -/
noncomputable def entReq (G : Game X Y A B) (p : ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ v ∈ G.qWinSet d, p ≤ v), (d : ℕ∞)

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

/-- The classical value of the game described by `C`. -/
noncomputable def cValue (C : CGame) : ℝ := C.toGame.cValue

/-- The entangled value of the game described by `C`. -/
noncomputable def qValue (C : CGame) : ℝ := C.toGame.qValue

/-- The commuting-operator value of the game described by `C`. -/
noncomputable def coValue (C : CGame) : ℝ := C.toGame.coValue

/-- The entanglement requirement of the game described by `C`. -/
noncomputable def entReq (C : CGame) (p : ℝ) : ℕ∞ := C.toGame.entReq p

/-- `CGame` is a tuple of natural numbers and lists of them. -/
def equivProd : CGame ≃ ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) where
  toFun C := (C.nX, C.nY, C.nA, C.nB, C.weights, C.wins)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable CGame := Primcodable.ofEquiv _ equivProd

end CGame

end MIPStar
