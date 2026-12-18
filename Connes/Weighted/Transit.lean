module

public import Connes.Weighted.ShortBlock

@[expose] public section
/-! A telescoping distance bound. The potential is the travelled
distance plus 1030 times the current energy root. Thus no factor
proportional to the number of blocks is lost on the initial error. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n i j m : ℕ} {a r : ℝ}

theorem short_one (ha : 0 ≤ a) (hr : r ≤ budget i a) (h : j ≤ i+7) (hj : j ≤ m+25) :
    r / 256 + 2^86 * budget (m+112) a ≤ budget j a := by
  have q : r / 256 = budget 8 r := by rw [budget,show tiny 8 = 1/256 by norm_num [tiny]]; ring
  rw [q]
  have v := budget_mono 8 hr
  rw [budget_apply] at v
  exact (add_le_add (v.trans (budget_le (n:=j+1) ha (by omega)))
    (budget_shift (k:=j+1) ha (by omega))).trans_eq (budget_double _ _)

theorem accumulate (ha : 0 ≤ a) (hi : i ≤ m+9) :
    1030 * budget i a + 384 * (1030 * (2^86 * budget (m+112) a) + 2 * budget (m+112) a) ≤
      (4096/3) * budget i a := by
  have v := budget_shift (m:=86) (n:=m+112) (k:=m+26) ha (by omega)
  have u := budget_le (n:=m+26) (m:=m+112) ha (by omega)
  have w := budget_shift (m:=17) (n:=m+26) (k:=i) ha (by omega)
  linarith only [u,v,w,budget_nonneg (m+26) ha]

variable [NeZero d] {B : Base d} {X : CMatrix d}

theorem Paid.transit (h : Paid B n 384 (budget (m+143) a) X)
    (hn : n = 2^22) (hm : m ≤ 5000) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a)
    (hr : Real.sqrt (cost B.G X) ≤ budget i a) (hi : i ≤ m+9)
    (k : ℕ) (hk : k ≤ 384) :
    Real.sqrt (cost B.G ((block B n ^ k) X)) ≤ budget (min (i+7*k) (m+25)) a ∧
    hsNorm (X - (block B n ^ k) X) + 1030 * Real.sqrt (cost B.G ((block B n ^ k) X)) ≤
      1030 * budget i a + k * (1030 * (2^86 * budget (m+112) a) + 2 * budget (m+112) a) := by
  induction k with
  | zero =>
    rw [pow_zero, Module.End.one_apply, mul_zero, add_zero, min_eq_left (by omega : i ≤ m+25),
      sub_self, hsNorm_zero, Nat.cast_zero, zero_mul]
    exact ⟨hr,by linarith only [hr]⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih (Nat.le_of_succ_le hk)
    have hs := (sound_block B n).pow k
    have w := h.shift (i:=k) (j:=0) (by omega)
    obtain ⟨l,q⟩ := w.short_gain hn hm ha (hs.pos hp) (hs.le_one hu) ((hs.hs X).trans hx)
    rw [pow_succ' (block B n), Module.End.mul_apply]
    refine ⟨q.trans (short_one ha u (by omega) (by omega)),?_⟩
    rw [Nat.cast_succ]
    have t := triangle X ((block B n ^ k) X) (block B n ((block B n ^ k) X))
    linarith only [t,l,q,v,Real.sqrt_nonneg (cost B.G ((block B n ^ k) X))]

theorem Paid.phase (h : Paid B n 384 (budget (m+143) a) X)
    (hn : n = 2^22) (hm : m ≤ 5000) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a)
    (hr : Real.sqrt (cost B.G X) ≤ budget i a) (hi : i ≤ m+9)
    (hj : m/2+100 ≤ i) :
    Real.sqrt (cost B.G ((block B n ^ 384) X)) ≤ (3/4)*budget (m+25) a ∧
    hsNorm (X - (block B n ^ 384) X) ≤ (4096/3) * budget i a := by
  have v := (h.transit hn hm ha hp hu hx hr hi 384 le_rfl).2
  have u := (h.transit hn hm ha hp hu hx hr hi 383 (by decide)).1
  rw [min_eq_right (by omega : m+25 ≤ i+7*383)] at u
  refine ⟨?_,le_trans ?_ (accumulate ha hi)⟩
  · have hs := (sound_block B n).pow 383
    have w := h.shift (i:=383) (j:=0) (by decide)
    have q := (w.short_gain hn hm ha (hs.pos hp) (hs.le_one hu) ((hs.hs X).trans hx)).2
    rw [show (384:ℕ) = 383+1 by decide,pow_succ' (block B n),Module.End.mul_apply]
    have e := budget_shift (m:=86) (n:=m+112) (k:=m+25+1) ha (by omega)
    linarith only [q,u,e,budget_double (m+25) a,budget_nonneg (m+25) ha]
  rw [Nat.cast_ofNat] at v
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans v

#print axioms Paid.phase
end MIPStar.Connes.Weighted
