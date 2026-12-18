module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Connes.RootSOS.Check
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Tactic.Ring

@[expose] public section
/-! KAZHDAN.md §2. Exact coefficient collection without sorting. A permutation
preserves the chosen labels and each coefficient is a difference of integer
potentials at successive sites. The sum vanishes against all functions of the
label. Actual word evaluations differ by the costs checked at those sites. -/

namespace MIPStar.Connes.RootSOS.Witness

open Finset

/-- Output of the numerical row checks. -/
def Rows (A : Witness) : Prop := ∀ i : Idx, A.rowCheck i = true

/-- A local edge of the permutation, together with its word proof. -/
structure Link (A : Witness) (i j : ℕ) : Prop where
  symm : A.raw i j = A.raw j i
  undoI : A.sourceI (A.targetI i j) (A.targetJ i j) = i
  undoJ : A.sourceJ (A.targetI i j) (A.targetJ i j) = j
  flow : A.potential i j + shift =
    A.raw i j + A.potential (A.targetI i j) (A.targetJ i j)
  same : A.label i j = A.label (A.targetI i j) (A.targetJ i j)
  valid : A.raw i j = shift ∨
    walk (A.product i j) (A.path i j) (A.count i j) = readWord (A.label i j) 4

variable {A : Witness}

theorem Rows.details (h : A.Rows) (i : Idx) :
    (∀ j < 121, A.cellCheck i j = true) ∧ tally (A.raw i) 121 = 121 * shift ∧
      tally (A.weight i) 121 = A.budget i := by
  simpa only [rowCheck, Bool.and_eq_true, beq_iff_eq, every_iff, and_assoc] using h i

theorem Rows.link (h : A.Rows) (i j : Idx) : A.Link i j := by
  have e := (h.details i).1 j j.isLt
  simp only [cellCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  rcases e with ⟨⟨⟨⟨⟨s, x⟩, y⟩, z⟩, k⟩, p⟩
  exact ⟨s,x,y,z,k,p⟩

theorem Rows.symmetric (h : A.Rows) (i j : Idx) : A.coeff i j = A.coeff j i := by
  rw [coeff, coeff, (h.link i j).symm]

theorem Rows.zero (h : A.Rows) (i : Idx) : (∑ j : Idx, (A.coeff i j : ℝ)) = 0 := by
  have e := (h.details i).2.1
  rw [tally_eq] at e
  have e' : (∑ j : Idx, (A.raw i j : ℝ)) = 121 * (shift : ℝ) := by exact_mod_cast e
  simp only [coeff, Int.cast_sub, Int.cast_natCast, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, e']
  norm_num

theorem Rows.price (h : A.Rows) :
    (∑ i : Idx, ∑ j : Idx, (A.weight i j : ℝ)) = tally A.budget 121 := by
  have t : (∑ i : Idx, ∑ j : Idx, A.weight i j) = tally A.budget 121 := by
    rw [tally_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [← tally_eq]
    exact (h.details i).2.2
  exact_mod_cast t

/-- The candidate permutation. Reducing modulo 121 in the checker gives valid sites. -/
def forward (B : Witness) (p : Site) : Site :=
  (⟨B.targetI p.1 p.2, Nat.mod_lt _ (by decide)⟩,
   ⟨B.targetJ p.1 p.2, Nat.mod_lt _ (by decide)⟩)

/-- A stored left inverse is enough for bijectivity. -/
def reverseEdge (B : Witness) (p : Site) : Site :=
  (⟨B.sourceI p.1 p.2, Nat.mod_lt _ (by decide)⟩,
   ⟨B.sourceJ p.1 p.2, Nat.mod_lt _ (by decide)⟩)

theorem Rows.bij (h : A.Rows) : Function.Bijective A.forward := by
  have hleft : Function.LeftInverse A.reverseEdge A.forward := by
    intro p
    exact Prod.ext (Fin.ext (h.link p.1 p.2).undoI) (Fin.ext (h.link p.1 p.2).undoJ)
  exact hleft.injective.bijective_of_finite

theorem Rows.diff (h : A.Rows) (i j : Idx) :
    (A.coeff i j : ℝ) =
      (A.potential i j : ℝ) - (A.potential (A.targetI i j) (A.targetJ i j) : ℝ) := by
  have flow := (h.link i j).flow
  have e : (A.potential i j : ℝ) + shift =
      (A.raw i j : ℝ) + A.potential (A.targetI i j) (A.targetJ i j) := by
    exact_mod_cast flow
  rw [coeff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  linarith only [e]

/-- Every integer coefficient cancels after collection. The test function can
be an indicator of any individual label. -/
theorem Rows.collect (h : A.Rows) (f : ℕ → ℝ) :
    (∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) * f (A.label i j)) = 0 := by
  let g : Site → ℝ := fun p => A.potential p.1 p.2 * f (A.label p.1 p.2)
  have t : (∑ p : Site, (g p - g (A.forward p))) = 0 := by
    rw [sum_sub_distrib, Fintype.sum_bijective A.forward h.bij
      (fun p => g (A.forward p)) g (fun _ => rfl), sub_self]
  rw [Fintype.sum_prod_type] at t
  refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) t
  dsimp only [g, forward]
  rw [h.diff, sub_mul, (h.link i j).same]

/-- A weighted path cost. Taking constant charge one gives `weight`. -/
def toll (W : Witness) (C : ℕ → ℕ) (i j : ℕ) :=
  (W.coeff i j).natAbs * fare C (W.path i j) (W.count i j)

theorem unit_toll (W : Witness) (i j : ℕ) : W.toll (fun _ => 1) i j = W.weight i j := by
  rw [toll, unit_fare, weight]

variable {G : Type*} [Group G] {ε K : ℝ} {C : ℕ → ℕ}
variable (D : Cost G) (u : Fin 6 → G) (hc : Charged u D ε C)
variable (hu : AllTriples (Signed (D.Near ε)) u)
variable (f : G → ℝ) (hk : 0 ≤ K) (hf : ∀ a b, |f a - f b| ≤ K * D.dist a b)

include hc hk hf in
theorem Rows.cell_bound (h : A.Rows) (i j : Idx) :
    A.coeff i j * f (ev u (A.product i j)) -
      A.coeff i j * f (ev u (readWord (A.label i j) 4)) ≤ A.toll C i j * (K * ε) := by
  rcases (h.link i j).valid with hz | hp
  · simp [toll, coeff, hz]
  rw [← mul_sub, toll, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  have hw := walk_cost u D hc (A.product i j) (A.path i j) (A.count i j)
  rw [hp, D.symm] at hw
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ((hf _ _).trans
    (mul_le_mul_of_nonneg_left hw hk)) (abs_nonneg _)).trans_eq ?_
  ring

include hc hk hf in
/-- Approximate collection with a separate weight for each kind of law. -/
theorem Rows.transport_weighted (h : A.Rows) :
    (∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) *
      f ((ev u (A.basis i))⁻¹ * ev u (A.basis j))) ≤
        (∑ i : Idx, ∑ j : Idx, (A.toll C i j : ℝ)) * (K * ε) := by
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => h.cell_bound D u hc f hk hf i j
  simp only [sum_sub_distrib, ← sum_mul, product, ev_red, ev_append, ev_rev] at t
  rw [h.collect (fun r => f (ev u (readWord r 4))), sub_zero] at t
  exact t

include hu hk hf in
/-- Approximate collection, charging one per signed-law insertion. -/
theorem Rows.transport (h : A.Rows) :
    (∑ i : Idx, ∑ j : Idx, (A.coeff i j : ℝ) *
      f ((ev u (A.basis i))⁻¹ * ev u (A.basis j))) ≤ (tally A.budget 121 : ℝ) * (K * ε) := by
  simpa only [unit_toll, h.price] using
    h.transport_weighted D u (unit_charged u D hu) f hk hf

#print axioms Rows.collect
#print axioms Rows.transport_weighted
#print axioms Rows.transport

end MIPStar.Connes.RootSOS.Witness
