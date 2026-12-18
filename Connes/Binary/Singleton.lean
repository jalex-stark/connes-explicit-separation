module

public import Connes.Binary.Swap

@[expose] public section
/-! A prover with at most one question or at most one answer permits
a comparison with deterministic strategies at every score. -/
namespace MIPStar.Connes.Binary

open scoped InnerProductSpace
noncomputable section

variable {X Y A B : Type*} [Fintype A] [Fintype B]
    {G : Game X Y A B} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

/-- Alice's marginal, independent of Bob's question. -/
def mass (S : CoStrategy X Y A B H) (x : X) (a : A) : ℝ :=
  (⟪S.ψ, S.alice x a S.ψ⟫_ℂ).re

theorem mass_nonneg (S : CoStrategy X Y A B H) (x a) : 0 ≤ mass S x a :=
  (S.alice_pos x a).re_inner_nonneg_right _

theorem sum_alice (S : CoStrategy X Y A B H) (x) :
    ∑ a, S.alice x a S.ψ = S.ψ := by
  rw [← _root_.sum_apply, S.alice_sum]
  rfl

theorem sum_bob (S : CoStrategy X Y A B H) (y) :
    ∑ b, S.bob y b S.ψ = S.ψ := by
  rw [← _root_.sum_apply, S.bob_sum]
  rfl

theorem mass_sum (S : CoStrategy X Y A B H) (x) : ∑ a, mass S x a = 1 := by
  simp only [mass, ← Complex.re_sum, ← inner_sum, sum_alice, inner_self_eq_norm_sq_to_K,
    S.norm_ψ]
  simp

theorem corr_sum (S : CoStrategy X Y A B H) (x y a) :
    ∑ b, S.corr x y a b = mass S x a := by
  simp only [CoStrategy.corr, ← Complex.re_sum, ← inner_sum, ← map_sum, sum_bob, mass]

theorem singleton_independent (S : CoStrategy X Y A B H)
    (h : Subsingleton X ∨ Subsingleton A) (x₀ x y a b) :
    S.corr x y a b = S.corr x₀ y a b := by
  rcases h with h | h
  · rw [h.elim x x₀]
  · have one (x : X) : S.alice x a = 1 := by
      have s := S.alice_sum x
      rw [Fintype.sum_eq_single a (fun i hi => (hi (h.elim i a)).elim)] at s
      exact s
    simp only [CoStrategy.corr,one]

variable [Fintype X] [Fintype Y]

/-- Weight collected by the fixed answers on this question pair. -/
def reward (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) :=
  if G.V x y a b then G.μ x y else 0

theorem by_answer (G : Game X Y A B) (p : Corr X Y A B) (x₀ : X)
    (h : ∀ x y a b, p x y a b = p x₀ y a b) :
    G.winProb p =
      ∑ a, ∑ y, ∑ b, (∑ x, reward G x y a b) * p x₀ y a b := by
  rw [Game.winProb]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
  rw [h x y a b, reward]
  split <;> simp

theorem fixed_score (G : Game X Y A B) (a : A) (g : Y → B) :
    G.winProb (Game.detCorr (fun _ => a) g) = ∑ y, ∑ x, reward G x y a (g y) := by
  rw [Game.winProb_detCorr, Finset.sum_comm]
  simp only [mul_ite,mul_one,mul_zero,reward]

/-- At fixed Alice answer, choose Bob's maximizing reply for each of his questions. -/
theorem fixed_bound (G : Game X Y A B) [Nonempty B]
    (S : CoStrategy X Y A B H) (x₀ : X) (a : A) :
    ∑ y, ∑ b, (∑ x, reward G x y a b) * S.corr x₀ y a b ≤ G.cValue * mass S x₀ a := by
  have t (y : Y) : ∃ b : B, ∀ c : B,
      (∑ x, reward G x y a c) ≤ ∑ x, reward G x y a b := by
    obtain ⟨b,_,h⟩ := Finset.exists_max_image Finset.univ
      (fun b => ∑ x, reward G x y a b) Finset.univ_nonempty
    exact ⟨b,fun c => h c (Finset.mem_univ c)⟩
  choose g hg using t
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (G.le_cValue (fun _ => a) g) (mass_nonneg S x₀ a))
  rw [fixed_score,Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← corr_sum S x₀ y a,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (hg y b) (S.corr_isProb.nonneg x₀ y a b)

/-- Even with arbitrary POVMs and dimensions, a trivial side makes the score classical. -/
theorem singleton_left (G : Game X Y A B) (h : Subsingleton X ∨ Subsingleton A) :
    G.coValue ≤ G.cValue := by
  by_cases ht : G.total = 0
  · rw [co_zero ht]
    exact G.cValue_nonneg
  have hx : Nonempty X := by
    by_contra! hempty
    exact ht (by simp [Game.total])
  have hy : Nonempty Y := by
    by_contra! hempty
    exact ht (by simp [Game.total])
  let x₀ := Classical.choice hx
  let y₀ := Classical.choice hy
  apply G.coValue_le G.cValue_nonneg
  intro H _ _ _ S
  haveI : Nonempty B := by
    by_contra! hempty
    have hm := S.corr_isProb.sum_eq_one x₀ y₀
    simp at hm
  rw [by_answer G S.corr x₀ (singleton_independent S h x₀)]
  apply le_trans (Finset.sum_le_sum fun a _ => fixed_bound G S x₀ a)
  rw [← Finset.mul_sum, mass_sum, mul_one]

theorem singleton_right (G : Game X Y A B) (h : Subsingleton Y ∨ Subsingleton B) :
    G.coValue ≤ G.cValue :=
  (swap_co_le G).trans ((singleton_left (swap G) h).trans (swap_c_le G))

theorem sub_fin {n : ℕ} (hn : n ≤ 1) : Subsingleton (Fin n) :=
  ⟨fun i j => by omega⟩

/-- Exact equality at every score for either trivial question or answer alphabet. -/
theorem singleton (C : CGame)
    (h : C.nX ≤ 1 ∨ C.nY ≤ 1 ∨ C.nA ≤ 1 ∨ C.nB ≤ 1) :
    C.cValue = C.qValue ∧ C.qValue = C.coValue := by
  have k : C.toGame.coValue ≤ C.toGame.cValue := by
    rcases h with hx | hy | ha | hb
    · exact singleton_left _ (.inl (sub_fin hx))
    · exact singleton_right _ (.inl (sub_fin hy))
    · exact singleton_left _ (.inr (sub_fin ha))
    · exact singleton_right _ (.inr (sub_fin hb))
  exact ⟨le_antisymm C.toGame.cValue_le_qValue (C.toGame.qValue_le_coValue.trans k),
    le_antisymm C.toGame.qValue_le_coValue (k.trans C.toGame.cValue_le_qValue)⟩

#print axioms mass_sum
#print axioms corr_sum
#print axioms singleton

end
end MIPStar.Connes.Binary
