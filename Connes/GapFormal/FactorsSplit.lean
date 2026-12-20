import Connes.GapFormal.LawPair

/-! correl.tex, sec:correl. Integrate against the first pair and the independent tail. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

variable {P Q C D : Fin (n+1) → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
    (H : ∀ i, Game (P i) (Q i) (C i) (D i))

/-- The family of games after removing the first coordinate (sec:correl). -/
def rest (i : Fin n) := H i.succ

/-- Sum over the first entry and then over the dependent tail (sec:correl). -/
lemma split_sum (f : (∀ i, P i) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, f (Fin.cons a b) := by
  rw [← (Fin.consEquiv P).sum_comp f,Fintype.sum_prod_type]
  rfl

/-- The product question law splits into its head and tail laws (sec:correl). -/
lemma head_prob (x : P 0) (y : Q 0)
    (u : ∀ i : Fin n, P i.succ) (v : ∀ i : Fin n, Q i.succ) :
    (game H).μ (Fin.cons x u) (Fin.cons y v) =
      (H 0).μ x y * (game (rest H)).μ u v := by
  rw [law,Fin.prod_univ_succ,law]
  simp [rest]

/-- Iterate the head and tail expectations to integrate over the product (sec:correl). -/
lemma average (f : (∀ i, P i) → (∀ i, Q i) → ℝ) :
    avg (game H) f = avg (H 0) (fun x y =>
      avg (game (rest H)) (fun u v => f (Fin.cons x u) (Fin.cons y v))) := by
  unfold avg
  rw [split_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [split_sum (P:=Q)]
  rw [sum_comm]
  simp only [head_prob,mul_sum,mul_assoc]

#print axioms head_prob
#print axioms average
end MIPStar.GapFormal.Independent
