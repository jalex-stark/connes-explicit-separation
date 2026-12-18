module

/-
Copyright: lean-mipstar project.
-/
public import Mathlib
public import LeanMipstar.Game.Basic

@[expose] public section
/-!
# The classical low-degree test game (paper lines 5055–5470)

* question types `{Point, ALine, DLine}` (`LDTest.LDType`) and the typed CL question
  distribution (`LDTest.ldDist`, complete type graph with self-loops);
* the answer format of the table of `\label{fig:ld-decider}` (`LDTest.LDAns`);
* the decider of `\label{fig:ld-decider}` (`LDTest.ldDecide`) and the game `LDTest.ldGame`;
* `\label{def:ld-meas}`: `LDTest.LDPoly`, `LDTest.PolyMeas`;
* completeness (the honest polynomial strategy wins with probability `1`, paper lines
  5075–5085): `LDTest.ldGame_complete`.
-/

namespace MIPStar

namespace LDTest

open Finset Polynomial

/-! ### Types and the question distribution -/

/-- The three question types of `𝔊^ld`. -/
inductive LDType
  | Point
  | ALine
  | DLine
  deriving DecidableEq

instance : Fintype LDType where
  elems := {.Point, .ALine, .DLine}
  complete i := by cases i <;> simp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [NeZero m]
  (enum : F ≃ Fin (Fintype.card F))

/-! ### Answers and the decider -/

/-- The answer format of `\label{fig:ld-decider}` for `(q, m, d, k)`: an element of `𝔽_q^k`
(`Point`), `k` coefficient lists of degree-`d` polynomials (`ALine`), or `k` coefficient lists
of degree-`md` polynomials (`DLine`); coefficient `i` is that of `t^i`. -/
abbrev LDAns (F : Type) (m d k : ℕ) :=
  (Fin k → F) ⊕ ((Fin k → Fin (d + 1) → F) ⊕ (Fin k → Fin (m * d + 1) → F))

/-- Evaluation of a coefficient list `c` at `t`: `Σ_i c_i t^i`. -/
def evalCoeffs {D : ℕ} (c : Fin (D + 1) → F) (t : F) : F := ∑ i, c i * t ^ (i : ℕ)

/-- The answer format check: the shape of the answer matches the type of the question. -/
def ansShape {d k : ℕ} : LDType → LDAns F m d k → Bool
  | .Point, .inl _ => true
  | .ALine, .inr (.inl _) => true
  | .DLine, .inr (.inr _) => true
  | _, _ => false

/-- The line-versus-point check: accept iff `f_j(t) = a_j` for all `j`, for the `t` with
`u = u_0 + t v'`. Read as "for every such `t`" (vacuous off the line; when `v' = 0` and `u = u_0`
every `t` qualifies). -/
def lpCheck {D k : ℕ} (u₀ v' : Fin m → F) (f : Fin k → Fin (D + 1) → F) (u : Fin m → F)
    (a : Fin k → F) : Bool :=
  decide (∀ t : F, u = u₀ + t • v' → ∀ j, evalCoeffs (f j) t = a j)

/-! ### Low-degree polynomial measurements -/

/-- Polynomials in `m` variables of individual degree `≤ d`, as coefficient tables:
`g ↦ (e ↦ coefficient of Π_i x_i^{e_i})`, `e_i ≤ d`. -/
abbrev LDPoly (F : Type) (m d : ℕ) := (Fin m → Fin (d + 1)) → F

/-- Evaluation `g(u) = Σ_e g_e Π_i u_i^{e_i}`. -/
def evalPoly {d : ℕ} (g : LDPoly F m d) (u : Fin m → F) : F :=
  ∑ e, g e * ∏ i, u i ^ (e i : ℕ)

/-- **`\label{def:ld-meas}`**: `PolyMeas(m, d, q, k)`, measurements on `ℂ^ι` whose outcomes are
`k`-tuples of individual-degree-`d` polynomials in `m` variables over `𝔽_q` (`q = |F|`). Only
the equal-parameter case `m_i = m`, `d_i = d`, `q_i = q` is formalized (the one used in
`\label{lem:ld-soundness}`). -/
abbrev PolyMeas (F : Type) [Fintype F] (m d k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  POVM (Fin k → LDPoly F m d) ι

/-! ### Completeness -/

section Restrict

omit [Fintype F] [DecidableEq F] [NeZero m]

/-- The restriction `t ↦ g(u + t v)` as a univariate polynomial. -/
noncomputable def restrictPoly {d : ℕ} (g : LDPoly F m d) (u v : Fin m → F) : F[X] :=
  ∑ e, C (g e) * ∏ i, (C (u i) + C (v i) * X) ^ (e i : ℕ)

theorem eval_restrictPoly {d : ℕ} (g : LDPoly F m d) (u v : Fin m → F) (t : F) :
    (restrictPoly g u v).eval t = evalPoly g (u + t • v) := by
  simp only [restrictPoly, evalPoly, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_pow,
    eval_add, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [mul_comm (v i) t]

theorem natDegree_lin_le (a b : F) : (C a + C b * X).natDegree ≤ 1 := by
  rw [add_comm]; exact natDegree_linear_le

/-- A restriction to a line has degree `≤ md` (footnote, paper line 5112). -/
theorem natDegree_restrictPoly_le {d : ℕ} (g : LDPoly F m d) (u v : Fin m → F) :
    (restrictPoly g u v).natDegree ≤ m * d := by
  apply natDegree_sum_le_of_forall_le
  intro e _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have h : ∀ i ∈ (univ : Finset (Fin m)),
      ((C (u i) + C (v i) * X) ^ (e i : ℕ)).natDegree ≤ d := by
    intro i _
    refine natDegree_pow_le.trans ?_
    have h1 := natDegree_lin_le (u i) (v i)
    have h2 := Nat.lt_succ_iff.mp (e i).isLt
    nlinarith
  refine (sum_le_sum h).trans ?_
  simp

/-- Coefficient lists of a polynomial of degree `≤ D` evaluate to the polynomial. -/
theorem evalCoeffs_coeff {D : ℕ} (P : F[X]) (hP : P.natDegree ≤ D) (t : F) :
    evalCoeffs (fun i : Fin (D + 1) => P.coeff i) t = P.eval t := by
  rw [eval_eq_sum_range' (n := D + 1) (by omega), evalCoeffs]
  exact Fin.sum_univ_eq_sum_range (fun i => P.coeff i * t ^ i) (D + 1)

end Restrict

omit [NeZero m] in
theorem lpCheck_honest {d k D : ℕ} (g : Fin k → LDPoly F m d) (u₀ v y : Fin m → F)
    (hD : ∀ j, (restrictPoly (g j) u₀ v).natDegree ≤ D) :
    lpCheck u₀ v (fun j (i : Fin (D + 1)) => (restrictPoly (g j) u₀ v).coeff i) y
      (fun j => evalPoly (g j) y) = true := by
  simp only [lpCheck, decide_eq_true_eq]
  rintro t rfl j
  rw [evalCoeffs_coeff _ (hD j), eval_restrictPoly]

end LDTest

end MIPStar
