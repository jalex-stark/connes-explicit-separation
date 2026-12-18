module

public import Connes.Binary.Base

@[expose] public section
/-! Exchanging the two provers. The commuting model uses arbitrary POVMs,
so the exchange of their products uses the explicit commutation hypothesis. -/
namespace MIPStar.Connes.Binary

noncomputable section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {W : ℝ}

/-- Exchange questions, answers and the arguments of the winning predicate. -/
def swap (G : Game X Y A B) : Game Y X B A where
  w y x := G.w x y
  w_nonneg y x := G.w_nonneg x y
  V y x b a := G.V x y a b

omit [Fintype A] [Fintype B] in
theorem swap_μ (G : Game X Y A B) (x y) : (swap G).μ y x = G.μ x y := by
  have ht : (swap G).total = G.total := by
    unfold Game.total
    rw [Finset.sum_comm]
    rfl
  rw [Game.μ, ht]
  rfl

omit [Fintype A] [Fintype B] in
theorem Budget.swap (w : Budget G W) : Budget (Binary.swap G) W := by
  refine ⟨w.one,?_⟩
  intro y x
  rw [swap_μ]
  exact w.scale x y

theorem swap_classical (G : Game X Y A B) (f : X → A) (g : Y → B) :
    (swap G).winProb (Game.detCorr g f) = G.winProb (Game.detCorr f g) := by
  rw [Game.winProb_detCorr, Game.winProb_detCorr, Finset.sum_comm]
  simp only [swap_μ]
  rfl

theorem Perfect.unswap (h : Perfect (swap G)) : Perfect G := by
  obtain ⟨g,f,t⟩ := h
  rw [swap_classical] at t
  exact ⟨f,g,t⟩

theorem swap_c_le (G : Game X Y A B) : (swap G).cValue ≤ G.cValue := by
  apply Game.cValue_le _ G.cValue_nonneg
  intro g f
  rw [swap_classical]
  exact G.le_cValue f g

/-- The same Hilbert space supports both orders of the questions. -/
def exchange {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) : CoStrategy Y X B A H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice := S.bob
  bob := S.alice
  alice_pos := S.bob_pos
  bob_pos := S.alice_pos
  alice_sum := S.bob_sum
  bob_sum := S.alice_sum
  comm y x b a := (S.comm x y a b).symm

omit [Fintype X] [Fintype Y] in
theorem exchange_corr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : CoStrategy X Y A B H) (x y a b) :
    (exchange S).corr y x b a = S.corr x y a b := by
  have hc : S.alice x a (S.bob y b S.ψ) = S.bob y b (S.alice x a S.ψ) :=
    congrArg (fun T : H →L[ℂ] H => T S.ψ) (S.comm x y a b)
  rw [CoStrategy.corr, CoStrategy.corr,hc]
  rfl

theorem swap_score (G : Game X Y A B) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : CoStrategy X Y A B H) :
    (swap G).winProb (exchange S).corr = G.winProb S.corr := by
  rw [Game.winProb,Game.winProb,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [swap_μ,Finset.sum_comm]
  simp only [exchange_corr]
  rfl

theorem swap_co_le (G : Game X Y A B) : G.coValue ≤ (swap G).coValue := by
  apply G.coValue_le (swap G).coValue_nonneg
  intro H _ _ _ S
  rw [← swap_score]
  exact Game.le_coValue _ _

#print axioms swap_c_le
#print axioms swap_co_le

end
end MIPStar.Connes.Binary
