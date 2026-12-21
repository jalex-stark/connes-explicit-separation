import Connes.Phase3Small.BranchResult

/-! Combine the three charges *before* applying Cauchy to the nine
measured sign errors. The maximizing columns may coincide. -/
namespace MIPStar.Connes.Phase3Small.Sector
open Square Finset
noncomputable section
variable {ρ : J → J → ℝ} {δ : ℝ}

structure Peak (ρ : J → J → ℝ) where
  x : J
  y : J
  row : ∀ i, ρ 0 i ≤ ρ 0 x
  col : ∀ i, colCost ρ i ≤ colCost ρ y

theorem peak (ρ : J → J → ℝ) : Nonempty (Peak ρ) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image univ (ρ 0) univ_nonempty
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image univ (colCost ρ) univ_nonempty
  exact ⟨⟨x,y,fun i => hx i (mem_univ _),fun i => hy i (mem_univ _)⟩⟩

def A (p : Peak ρ) := (massCost ρ + ρ 0 p.x)/2
def B (p : Peak ρ) := ρ 0 p.x/2
def C (p : Peak ρ) := colCost ρ p.y + rowCost ρ/2

end
end MIPStar.Connes.Phase3Small.Sector
