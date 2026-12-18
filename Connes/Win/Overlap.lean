module

public import Connes.Win.State

@[expose] public section
/-! SQUARES.md §2, cancellation on the two chosen endpoints.
No compatibility is needed on the other pair in the matching. -/
namespace MIPStar.Connes.Win

open Finset
noncomputable section

variable {G : Type} [Group G]

/-- A vertex labeling realizing both ordered box labels simultaneously. -/
def boxPot (m : Fin 3) (z : Fin 2 → G) (i : Fin 4) : G :=
  if i = (ends m 0).1 then z 0 else if i = (ends m 1).1 then z 1 else 1

theorem boxPot_edge (m : Fin 3) (z : Fin 2 → G) (p : Fin 2) :
    boxPot m z (ends m p).1 * (boxPot m z (ends m p).2)⁻¹ = z p := by
  fin_cases m <;> fin_cases p <;> simp [boxPot,ends]

omit [Group G] in
theorem sum_edge (m : Fin 3) (p : Fin 2) (b : Fin 4) (x : Fin 4 → ℤ)
    (F : Fin 4 → K G) :
    ∑ i, ((edgeVec m p b i : ℂ) * x i) • F i =
      (x (ends m p).1 : ℂ) • F (ends m p).1 +
      ((pm (sign b 1) : ℂ) * x (ends m p).2) • F (ends m p).2 := by
  rw [← sum_subset (subset_univ ({(ends m p).1, (ends m p).2} : Finset (Fin 4))) ?_]
  · rw [sum_pair (ends_ne m p),edge_left,edge_right,Int.cast_one,one_mul]
  · intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    rw [edge_off m p b i hi.1 hi.2, Int.cast_zero,zero_mul,zero_smul]

theorem edge_identity {j : G} (hc : ∀ g : G, j*g = g*j) {x y u v : G} (f : Bool)
    (h : x * y⁻¹ = (if f then j else 1) * (u * v⁻¹)) :
    y⁻¹ * v = (if f then j else 1) * (x⁻¹ * u) := by
  have he (g : G) : (if f then j else 1) * g = g * (if f then j else 1) := by
    cases f
    · simp
    · exact hc g
  rw [← mul_assoc, he x⁻¹, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc,h,
    mul_assoc, inv_mul_cancel_right]

variable {j : G}

/-- A forbidden sign comparison has zero joint probability on the trace vector. -/
theorem edge_zero (hj : j*j = 1) (hc : ∀ g : G, j*g = g*j)
    (v : Fin 4 → G) (m : Fin 3) (z : Fin 2 → G) (p : Fin 2) (b : Fin 4)
    (n : ℤ) (x : Fin 4 → ℤ) (f : Bool)
    (he : v (ends m p).1 * (v (ends m p).2)⁻¹ = (if f then j else 1) * z p)
    (hs : x (ends m p).1 + pm f * (pm (sign b 1) * x (ends m p).2) = 0) :
    effect .L v n x (effect .R (boxPot m z) 2 (edgeVec m p b) (state j)) = 0 := by
  apply effect_zero hc
  intro t
  rw [sum_edge]
  rw [← boxPot_edge m z p] at he
  rw [edge_identity hc f he, mul_assoc (if f then j else 1), token_sign hj,
    smul_smul, mul_comm _ (pm f : ℂ), ← add_smul]
  have h : (x (ends m p).1 : ℂ) +
      pm f * ((pm (sign b 1) : ℂ) * x (ends m p).2) = 0 := by exact_mod_cast hs
  rw [h,zero_smul]

/-- A first-row coordinate outside Bob's pair has zero overlap on both endpoints. -/
theorem miss_zero (hc : ∀ g : G, j*g = g*j) (m : Fin 3) (z : Fin 2 → G)
    (p : Fin 2) (a b : Fin 4) (lo : gray a ≠ (ends m p).1) (hi : gray a ≠ (ends m p).2) :
    effect .L (fun _ => (1 : G)) (size 0) (alice 0 a)
      (effect .R (boxPot m z) 2 (edgeVec m p b) (state j)) = 0 := by
  apply effect_zero hc
  intro t
  rw [sum_edge]
  simp [alice,lo,hi]

#print axioms edge_zero
#print axioms miss_zero

end
end MIPStar.Connes.Win
