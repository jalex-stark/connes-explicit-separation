module

public import Connes.RootSOS.Checked
public import Connes.RootSOS.Form
public import Mathlib.Tactic.Abel

@[expose] public section
/-! KAZHDAN.md §2, exact gap and stability of the quadratic inequality for orbit
kernels. Rank, completeness and faithfulness of the action play no role. -/

namespace MIPStar.Connes.RootSOS

open Witness Finset
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]

/-- The Laplacian on an orbit, with inverses included as separate entries. -/
def lap (u : Fin 6 → G) (v : G → V) : V :=
  ∑ i : Fin 6, ((v 1 + v 1) - (v (u i) + v ((u i)⁻¹)))

/-- Energy contributed by the six positive generators. -/
def movement (B : Form V) (u : Fin 6 → G) (v : G → V) : ℝ :=
  ∑ i : Fin 6, B (v (u i) - v 1) (v (u i) - v 1)

omit [Module ℝ V] in
theorem lap_words (u : Fin 6 → G) (v : G → V) :
    (∑ i : Fin 12, (v (ev u (cert.basis i)) - v 1)) = -lap u v := by
  rw [Fin.sum_univ_add (a := 6) (b := 6), ← sum_add_distrib, lap, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.val_castAdd, Fin.val_natAdd, posChecked, negChecked, ev_single, ev_single,
    letter_flip, letter_pos]
  abel

theorem movement_words (B : Form V) (u : Fin 6 → G) (v : G → V) :
    (∑ i : Fin 6, B (v (ev u (cert.basis i)) - v 1) (v (ev u (cert.basis i)) - v 1)) =
      movement B u v := by
  refine sum_congr rfl fun i _ => ?_
  rw [posChecked, ev_single, letter_pos]

variable {B : Form V}

/-- The uncollected quadratic estimate for the explicit integer certificate. -/
theorem orbit_bound (u : Fin 6 → G) (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b))) :
    538000 * movement B u v ≤ 2000000 * B (lap u v) (lap u v) +
      ∑ i : Idx, ∑ j : Idx, (cert.coeff i j : ℝ) *
        B (v 1) (v ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) := by
  have h : cert.Rows := rowsChecked
  have hs : cert.Factor := factorChecked
  have hz : v (ev u (cert.basis 120)) = v 1 := by rw [emptyChecked, ev_nil]
  have hp := h.form_bound hs hb (fun i => v (ev u (cert.basis i))) (v 1) hz
  rw [lap_words u v, movement_words B u v] at hp
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hp
  have he (i j : Idx) :
      B (v (ev u (cert.basis i))) (v (ev u (cert.basis j))) =
      B (v 1) (v ((ev u (cert.basis i))⁻¹ * ev u (cert.basis j))) := hv _ _
  simp_rw [he] at hp
  exact hp

/-- KAZHDAN.md §2. Exact rational SOS with explicit tolerance for a K-Lipschitz
matrix coefficient. The factor 15148419/25000 is the full weighted rewrite cost. -/
theorem orbit_gap (u : Fin 6 → G) (D : Cost G) {ε K : ℝ}
    (hu : AllTriples (Signed (D.Near ε)) u)
    (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b)))
    (hk : 0 ≤ K)
    (hf : ∀ a b, |B (v 1) (v a) - B (v 1) (v b)| ≤ K * D.dist a b) :
    269/1000 * movement B u v ≤
      B (lap u v) (lap u v) + (15148419/25000) * (K * ε) := by
  have h : cert.Rows := rowsChecked
  have hp := orbit_bound u hb v hv
  have ht := h.transport D u hu (fun a => B (v 1) (v a)) hk hf
  rw [totalChecked] at ht
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [hp,ht]

open Classical in
/-- The discrete distance is used solely to remove all continuity assumptions
in the exact theorem. -/
noncomputable def discrete (G : Type*) [Group G] : Cost G where
  dist a b := if a = b then 0 else 1
  refl a := ite_eq_left rfl
  symm a b := by simp only [eq_comm]
  tri a b c := by
    by_cases h : a = b
    · subst b
      simp
    by_cases t : b = c
    · subst c
      simp
    simp only [h, t, ite_false]
    split <;> norm_num
  left a b c := by simp
  right a b c := by simp

/-- Exact law version of (2). It applies to every orbit with a positive
invariant real pairing, in particular to any real or complex unitary action. -/
theorem exact_gap (u : Fin 6 → G) (hu : AllTriples (Laws Eq) u)
    (hb : Positive B) (v : G → V)
    (hv : ∀ a b, B (v a) (v b) = B (v 1) (v (a⁻¹ * b))) :
    269/1000 * movement B u v ≤ B (lap u v) (lap u v) := by
  classical
  let D := discrete G
  let K := 2 * B (v 1) (v 1)
  have h0 : 0 ≤ K := mul_nonneg (by norm_num) (hb.nonneg _)
  have hu' : AllTriples (Signed (D.Near 0)) u := by
    intro i
    have eq (a b : G) (e : a = b) : D.Near 0 a b := by rw [e, Cost.Near, D.refl]
    have t := hu i
    have ht : Laws (D.Near 0) (u i) (u (other i).1) (u (other i).2) :=
      ⟨eq _ _ t.ac, eq _ _ t.bc, eq _ _ t.ab⟩
    simpa only [mul_zero] using D.signed (by norm_num) ht
  have h1 (a : G) : |B (v 1) (v a)| ≤ B (v 1) (v 1) := by
    have e := hb.pair (v 1) (v a)
    rw [hv a a, inv_mul_cancel] at e
    linarith
  have hk (a b : G) : |B (v 1) (v a) - B (v 1) (v b)| ≤ K * D.dist a b := by
    by_cases e : a = b
    · subst b
      simp [D.refl]
    · change _ ≤ K * (if a = b then 0 else 1)
      rw [ite_eq_right e, mul_one]
      refine (abs_sub _ _).trans ?_
      unfold K
      linarith only [h1 a,h1 b]
  simpa only [mul_zero, add_zero] using orbit_gap u D hu' hb v hv h0 hk

#print axioms orbit_gap
#print axioms exact_gap

end MIPStar.Connes.RootSOS
