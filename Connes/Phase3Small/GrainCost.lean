import Connes.Phase3Small.Granular

namespace MIPStar.Connes.Phase3Small.Orbit
open Square Finset Sector
open Duo (Site)
noncomputable section
variable {ρ : J → J → ℝ} {δ : ℝ}

def initialWt (x i j : J) : ℕ := 683 +
  (if i=0 then if j=x then 1366 else 0 else 0)
theorem initialBound : ∀ x : J, (∑ j, ∑ i, (initialWt x i j)^2) ≤ 7930313 := by decide +kernel

theorem initialWeight (x : J) : energy (fun i j => (initialWt x i j : ℝ)) ≤ 7930313 := by
  change (∑ j, ∑ i, (initialWt x i j : ℝ)^2) ≤ 7930313
  exact_mod_cast initialBound x

theorem initialBill (p : Peak ρ) :
    (∑ j, ∑ i, (initialWt p.x i j : ℝ)*ρ i j) = 400 * initial (A p) (B p) := by
  simp only [initialWt,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [A,B,initial,massCost,colCost,Finset.sum_ite_eq']
  ring

theorem initialTotal (p : Peak ρ) (h : energy ρ ≤ 4*δ^2) (hd : 0 ≤ δ) :
    201/100 * initial (A p) (B p) + 41/10*δ ≤ 33*δ := by
  have v := (cauchy h (fun i j => (initialWt p.x i j : ℝ))).trans
    (mul_le_mul_of_nonneg_right (initialWeight p.x) (by positivity))
  rw [initialBill] at v
  nlinarith only [v,hd,sq_nonneg δ]

def briefWt (x i j : J) : ℕ := 1433 +
  (if i=0 then if j=x then 3082 else 0 else 0)
theorem briefBound : ∀ x : J, (∑ j, ∑ i, (briefWt x i j)^2) ≤ 36813137 := by decide +kernel

theorem briefWeight (x : J) : energy (fun i j => (briefWt x i j : ℝ)) ≤ 36813137 := by
  change (∑ j, ∑ i, (briefWt x i j : ℝ)^2) ≤ 36813137
  exact_mod_cast briefBound x

theorem briefBill (p : Peak ρ) :
    (∑ j, ∑ i, (briefWt p.x i j : ℝ)*ρ i j) = 400 * brief (A p) (B p) := by
  simp only [briefWt,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [A,B,brief,cost,massCost,colCost,Finset.sum_ite_eq']
  ring

theorem briefTotal (p : Peak ρ) (h : energy ρ ≤ 4*δ^2) (hd : 0 ≤ δ) :
    201/100 * brief (A p) (B p) + 41/10*δ ≤ 66*δ := by
  have v := (cauchy h (fun i j => (briefWt p.x i j : ℝ))).trans
    (mul_le_mul_of_nonneg_right (briefWeight p.x) (by positivity))
  rw [briefBill] at v
  nlinarith only [v,hd,sq_nonneg δ]

theorem local_cost (p : Peak ρ) (h : energy ρ ≤ 4*δ^2) (hd : 0 ≤ δ) (u v : Site) :
    201/100 * price u.1 v.1 v.2 (A p) (B p) (C p) + 41/10*δ ≤ (units u v : ℝ)*δ := by
  unfold price units
  split
  · simpa only [Nat.cast_ofNat] using initialTotal p h hd
  split
  · simpa only [Nat.cast_ofNat] using briefTotal p h hd
  have t := total p h hd
  unfold drift at t
  push_cast
  linarith only [t,hd]

#print axioms local_cost
end
end MIPStar.Connes.Phase3Small.Orbit
