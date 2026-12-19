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

def wt (x y i j : J) : ℕ := 1683 +
  (if i=0 then if j=x then 4932 else 0 else 0) +
  (if j=y then 1132 else 0) + (if i=0 then 566 else 0)

theorem bound : ∀ x y : J, (∑ j, ∑ i, (wt x y i j)^2) ≤ 106400377 := by decide +kernel

theorem weight (x y : J) : energy (fun i j => (wt x y i j : ℝ)) ≤ 106400377 := by
  change (∑ j, ∑ i, (wt x y i j : ℝ)^2) ≤ 106400377
  exact_mod_cast bound x y

theorem bill (p : Peak ρ) :
    (∑ j, ∑ i, (wt p.x p.y i j : ℝ)*ρ i j) = 400 * Gauge.cost (A p) (B p) (C p) := by
  simp only [wt,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [A,B,C,Gauge.cost,massCost,colCost,rowCost,Finset.sum_ite_eq',← Finset.mul_sum]
  ring

theorem total (p : Peak ρ) (h : energy ρ ≤ 4*δ^2) (hd : 0 ≤ δ) :
    drift (A p) (B p) (C p) ≤ 104*δ := by
  have v := (cauchy h (fun i j => (wt p.x p.y i j : ℝ))).trans
    (mul_le_mul_of_nonneg_right (weight p.x p.y) (by positivity))
  rw [bill] at v
  unfold drift
  nlinarith only [v,hd,sq_nonneg δ]

#print axioms total
end
end MIPStar.Connes.Phase3Small.Sector
