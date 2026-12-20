import Connes.GapFormal.FactorsSplit

/-! correl.tex, sec:correl. Tensorization of maximal correlation, including zero measures. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

variable (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {ρ : ℝ}

/-- Every nonempty and empty product inherits the common bound on centered covariance
(sec:correl). -/
theorem correlation (h : ∀ i, Correlation (G i) ρ) (hr : 0 ≤ ρ) :
    Correlation (game G) ρ := by
  induction n with
  | zero =>
    have p := correlation_product (game G) (fun _ => 1) (fun _ => 1) (by simp) (by simp)
      (by intros; simp [law])
    intro f g hf hg
    exact (p f g hf hg).trans (by rw [zero_mul,zero_mul]; positivity)
  | succ n ih =>
    by_cases e : (game (rest G)).total = 0
    · have z : (game G).total = 0 := by
        rw [total] at e
        rw [total,Fin.prod_univ_succ]
        exact mul_eq_zero_of_right _ e
      intro f g _ _
      simp [avg,Game.μ,z]
    have t := ih (rest G) (fun i => h i.succ)
    apply Law.strong hr
    intro f g hf hg
    rw [average] at hf hg
    rw [average,average,average]
    exact Law.nested (h 0) t hr e (fun x u => f (Fin.cons x u))
      (fun y v => g (Fin.cons y v)) hf hg

#print axioms correlation
end MIPStar.GapFormal.Independent
