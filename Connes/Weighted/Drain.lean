module

public import Connes.Weighted.Block

@[expose] public section
/-! Each block gains seven binary places in the energy root until the
floor 2⁻⁵³¹⁰. A phase of 4096 such blocks costs at most 24 binary places
in the distance from its starting point. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n i j : ℕ} {a r : ℝ}

theorem decay_one (ha : 0 ≤ a) (hr : r ≤ budget i a) (h : j ≤ i+7) (hj : j ≤ 5310) :
    r / 256 + 2^86 * budget 5410 a ≤ budget j a := by
  have q : r / 256 = budget 8 r := by rw [budget,show tiny 8 = 1/256 by norm_num [tiny]]; ring
  rw [q]
  have hm := budget_mono 8 hr
  rw [budget_apply] at hm
  exact (add_le_add (hm.trans (budget_le (n:=j+1) ha (by omega)))
    (budget_shift (k:=j+1) ha (by omega))).trans_eq (budget_double _ _)

theorem step_cost (ha : 0 ≤ a) (hr : r ≤ budget i a) (hi : 24 ≤ i) (hj : i ≤ 5310) :
    1024*r + 2*budget 5410 a ≤ budget (i-12) a := by
  have h := (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 1024)).trans
    (budget_scale (k:=i-11) (m:=10) ha (by norm_num) (by omega))
  have u := budget_scale (n:=5410) (k:=i-11) (m:=1) ha
    (show (2:ℝ) ≤ 2^1 by norm_num) (by omega)
  exact (add_le_add h u).trans (budget_sum ha (by omega) (by omega))

variable [NeZero d] {B : Base d} {X : CMatrix d}

theorem Paid.iterate (h : Paid B n 4096 (budget 5470 a) X) (hn : n = 2^26) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a)
    (hr : Real.sqrt (cost B.G X) ≤ budget i a) (hi : 24 ≤ i) (hj : i ≤ 5310)
    (k : ℕ) (hk : k ≤ 4096) :
    Real.sqrt (cost B.G ((block B n ^ k) X)) ≤ budget (min (i+7*k) 5310) a ∧
    hsNorm (X - (block B n ^ k) X) ≤ k * budget (i-12) a := by
  induction k with
  | zero =>
    rw [pow_zero, Module.End.one_apply, mul_zero, add_zero, min_eq_left hj,
      sub_self, hsNorm_zero, Nat.cast_zero, zero_mul]
    exact ⟨hr,le_rfl⟩
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    obtain ⟨u,v⟩ := ih hk'
    have hs := (sound_block B n).pow k
    have w := h.shift (i:=k) (j:=0) (by omega)
    obtain ⟨m,q⟩ := w.gain hn ha (hs.pos hp) (hs.le_one hu) ((hs.hs X).trans hx)
    rw [pow_succ' (block B n), Module.End.mul_apply]
    refine ⟨q.trans (decay_one ha u (by omega) (by omega)),?_⟩
    have l := m.trans (step_cost ha (u.trans (budget_le ha (by omega))) hi hj)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (triangle _ ((block B n ^ k) X) _).trans (add_le_add v l)

theorem Paid.drain (h : Paid B n 4096 (budget 5470 a) X) (hn : n = 2^26) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a)
    (hr : Real.sqrt (cost B.G X) ≤ budget i a) (hi : 24 ≤ i) (hj : i ≤ 5310) :
    Real.sqrt (cost B.G ((block B n ^ 4096) X)) ≤ budget 5310 a ∧
    hsNorm (X - (block B n ^ 4096) X) ≤ budget (i-24) a := by
  obtain ⟨u,v⟩ := h.iterate hn ha hp hu hx hr hi hj 4096 le_rfl
  rw [min_eq_right (by omega : 5310 ≤ i+7*4096)] at u
  exact ⟨u,v.trans (budget_scale (m:=12) ha (by norm_num) (by omega))⟩

#print axioms Paid.drain
end MIPStar.Connes.Weighted
