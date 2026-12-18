module

public import Connes.RootSOS.Balance
public import Connes.RootSOS.Factor

@[expose] public section
/-! KAZHDAN.md §2, the augmented Gram identity. The zero row and column sums
permit translating every vector by the same amount. The last index then drops
out. The two remaining explicit corrections give exactly the squared Laplacian
and the six positive displacements. -/

namespace MIPStar.Connes.RootSOS.Witness

open Finset

variable {A : Witness} {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem Rows.sum_i (h : A.Rows) (f : ℕ → ℝ) :
    (∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) * f i) = 0 := by
  simp only [← sum_mul, h.zero, zero_mul, sum_const_zero]

theorem Rows.sum_j (h : A.Rows) (f : ℕ → ℝ) :
    (∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) * f j) = 0 := by
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) (h.sum_i f)
  rw [h.symmetric i j]

theorem Rows.translate (h : A.Rows) (B : Form V) (v : ℕ → V) (x : V) :
    (∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) * B (v i - x) (v j - x)) =
    ∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) * B (v i) (v j) := by
  simp only [map_sub, LinearMap.sub_apply, mul_sub, sum_sub_distrib]
  rw [h.sum_i (fun i => B (v i) x), h.sum_j (fun j => B x (v j)),
    h.sum_i (fun _ => B x x)]
  ring

theorem trim (A : Witness) (B : Form V) (v : ℕ → V) (hz : v 120 = 0) :
    (∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) * B (v i) (v j)) =
    ∑ i : Core, ∑ j : Core, (A.coeff i j : ℝ) * B (v i) (v j) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, hz, map_zero, LinearMap.zero_apply,
    mul_zero, sum_const_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, hz, map_zero, mul_zero, add_zero]

private theorem below {k n : ℕ} (h : k ≤ n) (f : ℕ → ℝ) :
    (∑ i : Fin n, if i.val < k then f i else 0) = ∑ i : Fin k, f i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_trunc (a := k) (b := m)]
  · simp
  · intro i
    simp

/-- The rank-one correction is the squared norm of the full sum. -/
theorem laplacian_form (B : Form V) (v : ℕ → V) :
    (∑ i : Core, ∑ j : Core, (liftD i j : ℝ) * B (v i) (v j)) =
    2000000 * B (∑ i : Fin 12, v i) (∑ j : Fin 12, v j) := by
  have e (i : Core) :
      (∑ j : Core, (liftD i j : ℝ) * B (v i) (v j)) =
      if i.val < 12 then ∑ j : Fin 12, 2000000 * B (v i) (v j) else 0 := by
    by_cases t : i.val < 12
    · simp only [liftD, t, true_and, ite_true, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
        ite_mul, zero_mul]
      exact below (k := 12) (n := 120) (by decide) (fun j => 2000000 * B (v i) (v j))
    · simp [liftD, t]
  simp_rw [e]
  rw [below (k := 12) (n := 120) (by decide)
    (fun i => ∑ j : Fin 12, 2000000 * B (v i) (v j))]
  simp only [map_sum, LinearMap.sum_apply, mul_sum]
  rw [sum_comm]

/-- The diagonal correction is exactly 538000 times the six squared lengths. -/
theorem energy_form (B : Form V) (v : ℕ → V) :
    (∑ i : Core, ∑ j : Core, (liftE i j : ℝ) * B (v i) (v j)) =
    538000 * ∑ i : Fin 6, B (v i) (v i) := by
  have e (i : Core) :
      (∑ j : Core, (liftE i j : ℝ) * B (v i) (v j)) =
      if i.val < 6 then 538000 * B (v i) (v i) else 0 := by
    by_cases t : i.val < 6
    · simp only [liftE, t, and_true, ite_true, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
        ite_mul, zero_mul, Fin.val_inj, sum_ite_eq, mem_univ]
    · simp [liftE, t]
  simp_rw [e]
  rw [below (k := 6) (n := 120) (by decide) (fun i => 538000 * B (v i) (v i)), mul_sum]

/-- The integer SOS inequality before paying for the relation uses. -/
theorem Rows.form_bound (h : A.Rows) (hs : A.Factor) {B : Form V} (hb : Positive B)
    (v : ℕ → V) (x : V) (he : v 120 = x) :
    538000 * (∑ i : Fin 6, B (v i - x) (v i - x)) ≤
    2000000 * B (∑ i : Fin 12, (v i - x)) (∑ i : Fin 12, (v i - x)) +
    ∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) * B (v i) (v j) := by
  let w := fun i => v i - x
  have hw : w 120 = 0 := by simp [w, he]
  have hp := hs.positive hb (fun i : Core => w i)
  simp only [gram, add_mul, sub_mul, sum_sub_distrib, sum_add_distrib] at hp
  rw [laplacian_form B w, energy_form B w, ← trim A B w hw, h.translate B v x] at hp
  rw [add_comm]
  exact sub_nonneg.mp hp

#print axioms Rows.form_bound

end MIPStar.Connes.RootSOS.Witness
