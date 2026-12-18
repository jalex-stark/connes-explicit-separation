module

public import Connes.ShearSharp.Transport

@[expose] public section
/-! The actual two endpoints of every certificate rewrite suffice for
the pointwise transport. Even for a zero coefficient we use the output
of the stored walk. No condition on the label of a zero cell is needed. -/

namespace MIPStar.Connes.Weighted

open RootSOS RootSOS.Witness Finset

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] {B : Form V}

def endpoints (u : Fin 6 → G) (p : Site) : G × G :=
  let w := cert.product p.1 p.2
  (ev u w, ev u (walk w (cert.path p.1 p.2) (cert.count p.1 p.2)))

theorem pointwise_cost (u : Fin 6 → G) (f : G → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ p, |f (endpoints u p).1 - f (endpoints u p).2| ≤ K) (i j : Idx) :
    cert.coeff i j * f (ev u (cert.product i j)) -
      cert.coeff i j * f (ev u (readWord (cert.label i j) 4)) ≤ cert.weight i j * K := by
  have h : cert.Rows := rowsChecked
  rcases (h.link i j).valid with hz | hw
  · simp [weight, coeff, hz]
  rw [← hw]
  by_cases hc : cert.count i j = 0
  · rw [hc, walk, sub_self]
    exact mul_nonneg (Nat.cast_nonneg _) hk
  rw [← mul_sub, weight, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hf (i,j)).trans ?_) (abs_nonneg _)
  apply le_mul_of_one_le_left hk
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc

theorem pointwise_transport (u : Fin 6 → G) (f : G → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ p, |f (endpoints u p).1 - f (endpoints u p).2| ≤ K) :
    (∑ i : Idx, ∑ j : Idx, (cert.coeff i j : ℝ) *
      f ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) ≤ 1211873520 * K := by
  have h : cert.Rows := rowsChecked
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => pointwise_cost u f hk hf i j
  simp only [sum_sub_distrib, ← sum_mul, product, ev_red, ev_append, ev_rev] at t
  rw [h.collect (fun r => f (ev u (readWord r 4))), sub_zero, h.price, totalChecked] at t
  norm_num only [Nat.cast_ofNat] at t
  exact t

theorem endpoint_gap (u : Fin 6 → G) (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b)))
    (f : G → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ p, |f (endpoints u p).1 - f (endpoints u p).2| ≤ K)
    (he : ∀ w : Word, w.length ≤ 4 → f (ev u w) = B (v 1) (v (ev u w))) :
    269/1000 * movement B u v ≤ B (lap u v) (lap u v) + (15148419/25000) * K := by
  have hp := orbit_bound u hb v hv
  have ht := pointwise_transport u f hk hf
  have hm (i j : Idx) :
      f ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j)) =
        B (v 1) (v ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) := by
    rw [← ev_rev, ← ev_append]
    apply he
    rw [List.length_append, rev, List.length_map, List.length_reverse]
    exact Nat.add_le_add (ShearSharp.basis_length _) (ShearSharp.basis_length _)
  simp_rw [hm] at ht
  linarith only [hp, ht]

#print axioms endpoint_gap

end MIPStar.Connes.Weighted
