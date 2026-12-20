import Connes.GapFormal.FactorsPlay

/-! PRODUCT_CODE.md §2. Matched labels and commuting value for independent, unlike factors. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Tsirelson
variable (G : ∀ i, Game (X i) (Y i) (A i) (B i))

/-- The summary alphabet can also vary by factor (PRODUCT_CODE.md §2). -/
theorem comparison (h : ∀ i, Comparison (G i)) : Comparison (game G) := by
  unfold Comparison at h
  choose C d f g e using h
  refine ⟨∀ i, C i,inferInstance,fun x y a i => f i (x i) (y i) (a i),
    fun x y b i => g i (x i) (y i) (b i),?_⟩
  intro x y a b
  simp only [game,decide_eq_true_eq,e,funext_iff]

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- Perfect commuting value is preserved without any finite-dimensional witness (PRODUCT_CODE.md
§2). -/
theorem perfect (h : ∀ i, (G i).coValue = 1) : (game G).coValue = 1 := by
  have w (i : Fin n) : ∃ p ∈ qc (X i) (Y i) (A i) (B i), (G i).winProb p = 1 := by
    obtain ⟨H,_,_,_,S,k⟩ := (G i).coValue_attained
    exact ⟨S.corr,⟨H,inferInstance,inferInstance,inferInstance,S,rfl⟩,k.trans (h i)⟩
  choose p k e using w
  obtain ⟨H,_,_,_,S,r⟩ := product p k
  apply le_antisymm (game G).coValue_le_one
  have t := (game G).le_coValue S
  simpa only [r,chance,e,prod_const_one] using t

#print axioms comparison
#print axioms perfect
end MIPStar.GapFormal.Independent
