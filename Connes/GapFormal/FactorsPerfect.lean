import Connes.GapFormal.FactorsPlay

/-! PRODUCT_CODE.md §2. Commuting value for independent, unlike factors. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Tsirelson
variable (G : ∀ i, Game (X i) (Y i) (A i) (B i))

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

#print axioms perfect
end MIPStar.GapFormal.Independent
