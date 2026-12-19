import Connes.BinaryScore.Score

/-! Single-event, double-event and marginal tests for an arbitrary finite answer set. -/
namespace MIPStar.Connes.EventScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

abbrev Left (X A : Type) := Option (X × A)
abbrev Right (X Y A : Type) := Y ⊕ Left X A
abbrev Transcript (X Y A B : Type) := Corr (Left X A) (Right X Y A) Bool B

def adj (m : ℕ) := 3*(3*m - 2)

theorem adj_real [Nonempty A] : (adj (Fintype.card A) : ℝ) = 9 * Fintype.card A - 6 := by
  have t : 2 ≤ 3*Fintype.card A := by have := Fintype.card_pos (α:=A); omega
  simp only [adj,Nat.cast_mul,Nat.cast_sub t]
  push_cast
  ring

def predicate (G : Game X Y A B) (e : Bool ≃ B) :
    Left X A → Right X Y A → Bool → B → Bool
  | some x, .inl y, a, b => !a || G.V x.1 y x.2 b
  | none, .inl _, _, _ => true
  | some x, .inr (some z), a, b =>
      if x.2 = z.2 then decide (a = e.symm b) else !(a && e.symm b)
  | some _, .inr none, a, _ => a
  | none, .inr (some _), _, b => e.symm b
  | none, .inr none, a, b => decide (a = e.symm b)

noncomputable section

variable (G : Game X Y A B) (e : Bool ≃ B)

def amount : Left X A → Right X Y A → ℝ
  | some x, .inl y => 16 * G.w x.1 y
  | none, .inl _ => 0
  | some x, .inr (some z) =>
      if x.1 = z.1 then (if x.2 = z.2 then adj (Fintype.card A) else 12:ℕ) *
        (∑ y, G.w x.1 y) else 0
  | some x, .inr none => 6 * ∑ y, G.w x.1 y
  | none, .inr (some z) => 6 * ∑ y, G.w z.1 y
  | none, .inr none => 0

theorem amount_nonneg (x : Left X A) (y : Right X Y A) : 0 ≤ amount G x y := by
  have k (x : X) : 0 ≤ ∑ y, G.w x y := Finset.sum_nonneg fun _ _ => G.w_nonneg _ _
  cases x <;> rcases y with _ | (_|_) <;> simp only [amount]
  · exact le_rfl
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (k _)
  · exact mul_nonneg (by norm_num) (G.w_nonneg _ _)
  · exact mul_nonneg (by norm_num) (k _)
  · split
    · exact mul_nonneg (Nat.cast_nonneg _) (k _)
    · exact le_rfl

def verifier : Game (Left X A) (Right X Y A) Bool B where
  w := amount G
  w_nonneg := amount_nonneg G
  V := predicate G e

variable (p : Transcript X Y A B)

def yes (x : X) (i j : A) := p (some (x,i)) (.inr (some (x,j))) true (e true)
def lyes (x : X) (i : A) := ∑ b, p (some (x,i)) (.inr none) true b
def ryes (x : X) (i : A) := ∑ a, p none (.inr (some (x,i))) a (e true)

def penalty (x : X) :=
  12 + 12*(∑ i, ∑ j, yes e p x i j) +
  (9*(Fintype.card A:ℝ)-12) * ((∑ i, lyes p x i)+(∑ i, ryes e p x i)) -
  18*(Fintype.card A:ℝ)*(∑ i, yes e p x i i)

def direct (x : X) (y : Y) :=
  ∑ i, ∑ b, if G.V x y i b then 0 else p (some (x,i)) (.inl y) true b

def offset (m : ℕ) : ℝ := 12*(m-1:ℝ)
def mass (m : ℕ) : ℝ := m*(21*(m:ℝ)+10)

end

#print axioms predicate
#print axioms verifier
#print axioms penalty
end MIPStar.Connes.EventScore
