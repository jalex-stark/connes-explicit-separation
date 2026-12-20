import Connes.GapFormal.Tables

/-! Dinur/paper/costproduct.tex, maximum lengths. Encoding a local question
is a deterministic map. Sum the original weights on its fibers, including all
overflows in the question flag. No independence between the two players. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {X Y U V A B C D : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

/-- Sum a finite law over fibers. Includes weights that are not normalized (sec:product). -/
def push (p : X → ℝ) (x : X → U) (i : U) := ∑ a, if x a = i then p a else 0

omit [Fintype U] in
/-- Pushing forward nonnegative weights preserves nonnegativity (sec:product). -/
lemma push_pos {p : X → ℝ} (hp : ∀ a, 0 ≤ p a) (x : X → U) (i : U) :
    0 ≤ push p x i :=
  sum_nonneg fun a _ => by split <;> [exact hp a; exact le_rfl]

/-- Compute expectations under a pushforward by composing the observable (sec:product). -/
lemma push_expect (p : X → ℝ) (x : X → U) (v : U → ℝ) :
    ∑ i, push p x i * v i = ∑ a, p a * v (x a) := by
  simp only [push, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Law of the two physically sent questions, in the original normalization (sec:product). -/
def mapped (G : Game X Y A B) (x : X → U) (y : Y → V)
    (test : U → V → C → D → Bool) : Game U V C D where
  w i j := push (fun a : X × Y => G.w a.1 a.2) (fun a => (x a.1, y a.2)) (i,j)
  w_nonneg _ _ := push_pos (fun _ => G.w_nonneg ..) _ _
  V := test

variable (G : Game X Y A B) (x : X → U) (y : Y → V) (test : U → V → C → D → Bool)

/-- Recover weighted sums on the original question pairs after relabeling (sec:product). -/
lemma mapped_sum (f : U → V → ℝ) :
    (∑ i, ∑ j, (mapped G x y test).w i j * f i j) =
      ∑ a, ∑ b, G.w a b * f (x a) (y b) := by
  simpa only [Fintype.sum_prod_type, mapped] using
    push_expect (fun a : X × Y => G.w a.1 a.2)
      (fun a => (x a.1,y a.2)) (fun i => f i.1 i.2)

/-- Local question maps preserve the total weight of the game (sec:product). -/
lemma mapped_total : (mapped G x y test).total = G.total := by
  simpa only [Game.total, mul_one] using mapped_sum G x y test (fun _ _ => 1)

/-- Pull a normalized average back along the two local maps (sec:product). -/
lemma mapped_avg (f : U → V → ℝ) :
    avg (mapped G x y test) f = avg G (fun a b => f (x a) (y b)) := by
  simp only [avg, Game.μ, mapped_total, div_mul_eq_mul_div, ← Finset.sum_div, mapped_sum]

/-- A common scale for the integer weights in a CGame (sec:product). -/
def Discrete (H : Game X Y A B) : Prop :=
  ∃ (c : ℝ) (w : X → Y → ℕ), c ≠ 0 ∧ ∀ a b, H.w a b = c * w a b

omit [Fintype X] [Fintype Y] in
/-- Taking powers preserves a common integer weight scale (sec:product). -/
theorem Discrete.power (h : Discrete G) (n : ℕ) : Discrete (G.pow n) := by
  obtain ⟨c,w,hc,hw⟩ := h
  refine ⟨c^n,fun a b => ∏ i, w (a i) (b i),pow_ne_zero _ hc,?_⟩
  intro a b
  simp only [Game.pow, hw, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_prod]

omit [Fintype U] [Fintype V] in
/-- Grouping question pairs preserves a common integer weight scale (sec:product). -/
theorem Discrete.mapped_game (h : Discrete G) : Discrete (mapped G x y test) := by
  obtain ⟨c,w,hc,hw⟩ := h
  refine ⟨c,fun i j => ∑ a : X × Y, if (x a.1,y a.2) = (i,j) then w a.1 a.2 else 0,hc,?_⟩
  intro i j
  simp only [mapped, push, hw, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum,
    mul_ite, mul_zero]

/-- Use the project's table format with unchanged finite and commuting values (sec:product). -/
theorem Discrete.table [Fintype A] [Fintype B] (h : Discrete G) :
    ∃ C : CGame, C.nX = Fintype.card X ∧ C.nY = Fintype.card Y ∧
      C.nA = Fintype.card A ∧ C.nB = Fintype.card B ∧
      C.coValue = G.coValue ∧ C.qValue = G.qValue := by
  obtain ⟨c,w,hc,hw⟩ := h
  let e := describe_labels G w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B) hc hw
  exact ⟨describe G w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B),rfl,rfl,rfl,rfl,e.co_eq.symm,e.q_eq.symm⟩

#print axioms mapped_avg
#print axioms Discrete.power
#print axioms Discrete.mapped_game
#print axioms Discrete.table
end MIPStar.GapFormal.Signal
