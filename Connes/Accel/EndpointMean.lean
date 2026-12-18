module

public import Connes.Accel.Coefficients

@[expose] public section
/-! Transport by mean absolute endpoint error. The zero-count case
is exact and disappears before the Cauchy–Schwarz bound. -/
namespace MIPStar.Connes.Accel

open Weighted RootSOS RootSOS.Witness Finset

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] {B : Form V}

theorem cell_cost (u : Fin 6 → G) (f : G → ℝ) {k : Site → ℝ} (hk : ∀ p, 0 ≤ k p)
    (hf : ∀ p, |f (endpoints u p).1 - f (endpoints u p).2| ≤ k p) (i j : Idx) :
    cert.coeff i j * f (ev u (cert.product i j)) -
      cert.coeff i j * f (ev u (readWord (cert.label i j) 4)) ≤ cert.weight i j * k (i,j) := by
  have h : cert.Rows := rowsChecked
  rcases (h.link i j).valid with hz | hw
  · simp [RootSOS.Witness.weight, coeff, hz]
  rw [← hw]
  by_cases hc : cert.count i j = 0
  · rw [hc, walk, sub_self]
    exact mul_nonneg (Nat.cast_nonneg _) (hk _)
  rw [← mul_sub, RootSOS.Witness.weight, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hf (i,j)).trans ?_) (abs_nonneg _)
  apply le_mul_of_one_le_left (hk _)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc

theorem mean_transport (u : Fin 6 → G) (f : G → ℝ) {k : Site → ℝ} (hk : ∀ p, 0 ≤ k p)
    (hf : ∀ p, |f (endpoints u p).1 - f (endpoints u p).2| ≤ k p) :
    (∑ i : Idx, ∑ j : Idx, (cert.coeff i j : ℝ) *
      f ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) ≤ 1211873520 * (∑ p, coef p * k p) := by
  have h : cert.Rows := rowsChecked
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => cell_cost u f hk hf i j
  simp only [sum_sub_distrib, product, ev_red, ev_append, ev_rev] at t
  rw [h.collect (fun r => f (ev u (readWord r 4))), sub_zero] at t
  apply t.trans_eq
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold coef
  dsimp only
  ring

theorem endpoint_mean (u : Fin 6 → G) (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b)))
    (f : G → ℝ) {k : Site → ℝ} (hk : ∀ p, 0 ≤ k p)
    (hf : ∀ p, |f (endpoints u p).1 - f (endpoints u p).2| ≤ k p)
    (he : ∀ w : Word, w.length ≤ 4 → f (ev u w) = B (v 1) (v (ev u w))) :
    269/1000 * movement B u v ≤ B (lap u v) (lap u v) + (15148419/25000) * (∑ p, coef p * k p) := by
  have hp := orbit_bound u hb v hv
  have ht := mean_transport u f hk hf
  have hm (i j : Idx) :
      f ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j)) =
        B (v 1) (v ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) := by
    rw [← ev_rev, ← ev_append]
    apply he
    rw [List.length_append, rev, List.length_map, List.length_reverse]
    exact Nat.add_le_add (ShearSharp.basis_length _) (ShearSharp.basis_length _)
  simp_rw [hm] at ht
  linarith only [hp, ht]

#print axioms endpoint_mean
end MIPStar.Connes.Accel
