import LeanMipstar.Game.Defs

/-!
# The statements

`HaltingReducesToQValueGap` is the main theorem of Ji, Natarajan, Vidick, Wright and Yuen,
"MIP* = RE" (arXiv:2001.04383), in its computability form: there is a computable map from Turing
machines to nonlocal games such that the game has entangled value `1` if the machine halts and at
most `1/2` if it does not. It is a `Prop` here, not a theorem: this project does not prove it.
The other three statements below are also stated as `Prop`s; the two semicomputability statements
are proved elsewhere in the project, and `TsirelsonSeparation` is derived from
`HaltingReducesToQValueGap` in `Main.lean`.

The paper's reduction is moreover polynomial-time in a succinct description of the game, which is
what places the halting problem in the complexity class MIP*. Time bounds are not modelled here.
Games are given explicitly (`CGame`), so the statements below are about computability only.
-/

namespace MIPStar

open Nat.Partrec (Code)

/-- **The main theorem of MIP\* = RE, in computability form** (Theorem 12.6 of
arXiv:2001.04383v4). There is a computable map `f` from programs to games such that
`ω*(f c) = 1` if `c` halts on input `0`, and `ω*(f c) ≤ 1/2` if it does not. The paper proves
more: the map is polynomial-time in a succinct description of the game, and on halting inputs a
finite-dimensional strategy wins with certainty. Not proved in this project. -/
def HaltingReducesToQValueGap : Prop :=
  ∃ f : Code → CGame, Computable f ∧
    ∀ c : Code, ((c.eval 0).Dom → (f c).qValue = 1) ∧ (¬(c.eval 0).Dom → (f c).qValue ≤ 1 / 2)

/-- The entangled value is lower semicomputable: the set of pairs `(C, a / (b + 1))` with
`a / (b + 1) < ω*(C)` is recursively enumerable. This is the ingredient behind the easy
inclusion "MIP\* ⊆ RE". Proved: `qValueLowerSemicomputable` in `Semidecide/Main.lean`. -/
def QValueLowerSemicomputable : Prop :=
  REPred fun p : CGame × ℕ × ℕ => (p.2.1 : ℝ) / (p.2.2 + 1) < p.1.qValue

/-- The commuting-operator value is upper semicomputable: the set of pairs `(C, a / (b + 1))` with
`ω^co(C) < a / (b + 1)` is recursively enumerable. This is the content of the convergence of the
Navascués–Pironio–Acín hierarchy. Proved: `coValueUpperSemicomputable` in
`NPA/SemidecideCoMain.lean`, via sum-of-squares certificates. -/
def CoValueUpperSemicomputable : Prop :=
  REPred fun p : CGame × ℕ × ℕ => p.1.coValue < (p.2.1 : ℝ) / (p.2.2 + 1)

/-- A negative answer to Tsirelson's problem, in the form: some game has entangled value strictly
below its commuting-operator value. -/
def TsirelsonSeparation : Prop := ∃ C : CGame, C.qValue < C.coValue

end MIPStar
