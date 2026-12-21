import Deprecated.Connes.Phase3Obstruction.ScaleSigns
import Connes.ShearSharp.Transport
import Deprecated.Connes.RootSOS.Unsigned

/-! Apply the orientation-sensitive charges to the weighted endpoint
collection from RootSOS.Balance and the orbit bound of ShearSharp.Transport. -/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open RootSOS RootSOS.Witness ShearSharp Finset
variable {G : Type*} [Group G] {ε K : ℝ}
variable (D : Cost G) (u : Fin 6 → G) (hc : Prices u D ε)
variable (f : G → ℝ) (hk : 0 ≤ K) (hf : ∀ a b, |f a - f b| ≤ K * D.dist a b)

include hc hk hf in
theorem cell (h : cert.Rows) (i j : Idx) :
    cert.coeff i j * f (ev u (cert.product i j)) -
      cert.coeff i j * f (ev u (readWord (cert.label i j) 4)) ≤ charge i j * (K * ε) := by
  rcases (h.link i j).valid with hz | hp
  · simp [charge, coeff, hz]
  rw [← mul_sub, charge, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  have hw := walkBound u D hc (cert.product i j) (cert.path i j) (cert.count i j)
  rw [hp, D.symm] at hw
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ((hf _ _).trans
    (mul_le_mul_of_nonneg_left hw hk)) (abs_nonneg _)).trans_eq ?_
  ring

include hc hk hf in
/-- Approximate collection with a separate weight for each kind of law. -/
theorem collect (h : cert.Rows) :
    (∑ i : Idx, ∑ j : Idx, (cert.coeff i j : ℝ) *
      f ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) ≤
        (∑ i : Idx, ∑ j : Idx, (charge i j : ℝ)) * (K * ε) := by
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => cell D u hc f hk hf h i j
  simp only [sum_sub_distrib, ← sum_mul, product, ev_red, ev_append, ev_rev] at t
  rw [h.collect (fun r => f (ev u (readWord r 4))), sub_zero] at t
  exact t

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : Form V}

theorem extensionBound (u : Fin 6 → G) (D : Cost G) {δ K : ℝ}
    (hu : Entries u D δ)
    (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b)))
    (f : G → ℝ) (hk : 0 ≤ K)
    (hf : ∀ a b, |f a - f b| ≤ K * D.dist a b)
    (he : ∀ w : Word, w.length ≤ 4 → f (ev u w) = B (v 1) (v (ev u w))) :
    269/1000 * movement B u v ≤
      B (lap u v) (lap u v) + (7881146144/2000000) * (K * δ) := by
  have h : cert.Rows := rowsChecked
  have hp := orbit_bound u hb v hv
  have ht := collect D u (signedPrices u D hu) f hk hf h
  have hm (i j : Idx) :
      f ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j)) =
        B (v 1) (v ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) := by
    rw [← ev_rev, ← ev_append]
    apply he
    rw [List.length_append, rev, List.length_map, List.length_reverse]
    exact Nat.add_le_add (basis_length _) (basis_length _)
  rw [total] at ht
  simp_rw [hm] at ht
  linarith only [hp, ht]

end MIPStar.Connes.Phase3Obstruction.Scale
