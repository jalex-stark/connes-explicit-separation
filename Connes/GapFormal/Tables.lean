import Connes.GapFormal.Correlated
import Connes.Amplify.Table
import Connes.Amplify.Labels

/-! Finite table realization of paper/game.tex and correl.tex, lem:correlated. Use the original
CGame encoding and four independent bijections. No extra questions or answers. -/
namespace MIPStar.GapFormal
open Connes.Amplify
set_option maxHeartbeats 1200000

section
variable {X Y A B : Type} {l r a b : ℕ} (G : Game X Y A B) (w : X → Y → ℕ)
  (x : X ≃ Fin l) (y : Y ≃ Fin r) (u : A ≃ Fin a) (v : B ≃ Fin b)

/-- A finite description with integer weights in the given labelling (lem:correlated). -/
def describe : CGame :=
  table (fun i j => w (x.symm i) (y.symm j))
    (fun i j s t => G.V (x.symm i) (y.symm j) (u.symm s) (v.symm t))

/-- Reindexing the verifier preserves the specified integer weights (lem:correlated). -/
theorem describe_w (i : X) (j : Y) :
    (describe G w x y u v).toGame.w (x i) (y j) = w i j := by
  unfold describe
  rw [CGame.toGame_w, table_weight, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Weight scaling cancels under normalization, including when the total is zero
(lem:correlated). -/
def describe_labels {c : ℝ} (hc : c ≠ 0) (hw : ∀ i j, G.w i j = c * (w i j : ℝ)) :
    Labels G (describe G w x y u v).toGame where
  x := x
  y := y
  a := u
  b := v
  law i j := by
    have ht : G.total = c * (describe G w x y u v).toGame.total := by
      unfold Game.total
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv x _ _ fun i => ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv y _ _ fun j => ?_
      rw [hw, describe_w]
    rw [Game.μ, Game.μ, ht, hw, mul_div_mul_left _ _ hc]
    exact congrArg (fun r : ℝ => r / (describe G w x y u v).toGame.total)
      (describe_w G w x y u v i j)
  accept i j s t := by
    unfold describe
    rw [table_accept]
    change G.V (x.symm (x i)) (y.symm (y j)) (u.symm (u s)) (v.symm (v t)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]

/-- Any game with a positive constant weight has the all-ones encoding (lem:correlated). -/
theorem uniform_description {c : ℝ} (hc : 0 < c) (hw : ∀ i j, G.w i j = c) :
    ∃ C : CGame, C.nX = Fintype.card X ∧ C.nY = Fintype.card Y ∧
      C.nA = Fintype.card A ∧ C.nB = Fintype.card B ∧
      (∀ i j, C.toGame.w i j = 1) ∧ C.coValue = G.coValue ∧ C.qValue = G.qValue := by
  let e := describe_labels G (fun _ _ => 1) (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B) hc.ne' (by simp [hw])
  refine ⟨describe G (fun _ _ => 1) (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B), rfl, rfl, rfl, rfl, ?_, e.co_eq.symm, e.q_eq.symm⟩
  intro i j
  unfold describe
  rw [CGame.toGame_w, table_weight, Nat.cast_one]

end

/-- The exact finite table of an unanchored all-win power (lem:correlated). -/
def powerTable (C : CGame) (n : ℕ) : CGame :=
  describe (C.toGame.pow n) (fun x y => ∏ i, C.weight (x i) (y i))
    finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv

/-- All four alphabets have the exact product cardinalities (lem:correlated). -/
theorem table_sizes (C : CGame) (n : ℕ) :
    (powerTable C n).nX = C.nX^n ∧ (powerTable C n).nY = C.nY^n ∧
    (powerTable C n).nA = C.nA^n ∧ (powerTable C n).nB = C.nB^n :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both trusted values are unchanged by the enumeration of strings (lem:correlated). -/
theorem table_values (C : CGame) (n : ℕ) :
    (powerTable C n).coValue = (C.toGame.pow n).coValue ∧
    (powerTable C n).qValue = (C.toGame.pow n).qValue := by
  let e := describe_labels (C.toGame.pow n) (fun x y => ∏ i, C.weight (x i) (y i))
    finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv finFunctionFinEquiv
    one_ne_zero (by intros; simp only [Game.pow, CGame.toGame_w, Nat.cast_prod, one_mul])
  exact ⟨e.co_eq.symm,e.q_eq.symm⟩

/-- lem:correlated for the finite, integer-weighted CGame constructor. -/
theorem correlated_table (C : CGame) [Nonempty (Fin C.nA)] [Nonempty (Fin C.nB)]
    {ρ δ : ℝ} {h : ℕ} (cmp : Comparison C.toGame) (mc : Correlation C.toGame ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : C.qValue ≤ 1 - δ) (hc : C.coValue = 1) (hh : 0 < h) :
    (powerTable C (2*h)).coValue = 1 ∧
    (powerTable C (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ))))) := by
  rw [(table_values C _).1, (table_values C _).2]
  exact correlated_power C.toGame cmp mc hr hr' hd hq hc hh

#print axioms uniform_description
#print axioms correlated_table
end MIPStar.GapFormal
