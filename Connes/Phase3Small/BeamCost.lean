import Connes.Phase3Small.BeamMove

namespace MIPStar.Connes.Phase3Small.Beam
open Square Finset Sector
open Duo (Site)
noncomputable section
variable {ρ : J → J → ℝ} {δ : ℝ}

def startCostWt (x i j : J) : ℕ := 200 +
  (if i=0 then if j=x then 883 else 0 else 0)
theorem startCostBound : ∀ x : J, (∑ j, ∑ i, (startCostWt x i j)^2) ≤ 1492889 := by decide +kernel

theorem startCostWeight (x : J) : energy (fun i j => (startCostWt x i j : ℝ)) ≤ 1492889 := by
  change (∑ j, ∑ i, (startCostWt x i j : ℝ)^2) ≤ 1492889
  exact_mod_cast startCostBound x

theorem startCostBill (p : Peak ρ) :
    (∑ j, ∑ i, (startCostWt p.x i j : ℝ)*ρ i j) = 400 * startCost (A p) (B p) := by
  simp only [startCostWt,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [A,B,startCost,short,massCost,colCost,Finset.sum_ite_eq']
  ring

theorem startCostTotal (p : Peak ρ) (h : energy ρ ≤ 4*δ^2) (hd : 0 ≤ δ) :
    201/100 * startCost (A p) (B p) + 41/10*δ ≤ 17*δ := by
  have v := (cauchy h (fun i j => (startCostWt p.x i j : ℝ))).trans
    (mul_le_mul_of_nonneg_right (startCostWeight p.x) (by positivity))
  rw [startCostBill] at v
  nlinarith only [v,hd,sq_nonneg δ]

def closeCostWt (x i j : J) : ℕ := 1033 +
  (if i=0 then if j=x then 2682 else 0 else 0)
theorem closeCostBound : ∀ x : J, (∑ j, ∑ i, (closeCostWt x i j)^2) ≤ 22337937 := by decide +kernel

theorem closeCostWeight (x : J) : energy (fun i j => (closeCostWt x i j : ℝ)) ≤ 22337937 := by
  change (∑ j, ∑ i, (closeCostWt x i j : ℝ)^2) ≤ 22337937
  exact_mod_cast closeCostBound x

theorem closeCostBill (p : Peak ρ) :
    (∑ j, ∑ i, (closeCostWt p.x i j : ℝ)*ρ i j) = 400 * closeCost (A p) (B p) := by
  simp only [closeCostWt,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [A,B,closeCost,short,massCost,colCost,Finset.sum_ite_eq']
  ring

theorem closeCostTotal (p : Peak ρ) (h : energy ρ ≤ 4*δ^2) (hd : 0 ≤ δ) :
    201/100 * closeCost (A p) (B p) + 41/10*δ ≤ 52*δ := by
  have v := (cauchy h (fun i j => (closeCostWt p.x i j : ℝ))).trans
    (mul_le_mul_of_nonneg_right (closeCostWeight p.x) (by positivity))
  rw [closeCostBill] at v
  nlinarith only [v,hd,sq_nonneg δ]


def units (u v : Site) : ℕ :=
  if Wide.lo v.1 v.2 = 0 then
    if u.1 = 0 then if u.2 = 0 then 17 else 33 else 52
  else Orbit.units u v

theorem local_cost (p : Peak ρ) (h : energy ρ ≤ 4*δ^2) (hd : 0 ≤ δ) (u v : Site) :
    201/100 * price u.1 v.1 u.2 v.2 (A p) (B p) (C p) + 41/10*δ ≤ (units u v : ℝ)*δ := by
  unfold price units
  split
  · split
    · split
      · simpa only [Nat.cast_ofNat] using startCostTotal p h hd
      simpa only [Nat.cast_ofNat] using Orbit.initialTotal p h hd
    simpa only [Nat.cast_ofNat] using closeCostTotal p h hd
  exact Orbit.local_cost p h hd _ _

#print axioms local_cost
end
end MIPStar.Connes.Phase3Small.Beam
