module

public import Connes.HingeTail
public import Connes.Weighted.Advance

@[expose] public section
/-! HINGE §6. Five recuts bridge the remaining exponent gap
for targets from 64 through 122. -/
namespace MIPStar.Connes.Hinge

open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n i j m p k l : ℕ} {a : ℝ} {B : Base d} {P Q : CMatrix d}

structure Schedule (B : Base d) (n : ℕ) (P Q : CMatrix d) (k i p l : ℕ) : Prop where
  proj : IsStarProjection Q
  energy : Real.sqrt (cost B.G Q) ≤ budget i (hsNorm P)
  mass : Account B n k (budget p (hsNorm P)) Q
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

theorem Schedule.size (h : Schedule B n P Q k i p l) :
    hsNorm Q ≤ 2 * hsNorm P := by
  rw [two_mul]
  exact (hs_triangle P Q).trans (add_le_add_right
    (h.near.trans (budget_self _ (hsNorm_nonneg _))) _)

theorem Schedule.advance [NeZero d] (h : Schedule B n P Q (9+k) i (p+1) (l+1))
    (hn : n = 2^18) (hm : m ≤ 122) (hi : m/2+40 ≤ i) (ht : i ≤ m+9)
    (hc : m+45 ≤ p) (hl : l ≤ m/2+21) (hj : 2*j ≤ i+m+10) :
    ∃ R, Schedule B n P R k j p l := by
  have ha := hsNorm_nonneg P
  have u := h.mass.mono (Nat.le_add_right 9 k) (budget_nonneg _ ha)
    (budget_le (n:=m+46) ha (by omega))
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  have r := u.run hn (by omega) ha h.proj.nonneg hu h.size
  obtain ⟨v,w⟩ := r.tail ha h.energy ht (by norm_num; omega)
  have hx := ((sound_block B n).pow 9).pos h.proj.nonneg
  have le : (7/4)*budget (m+24) (hsNorm P) ≤ 284*budget i (hsNorm P) := by
    linarith only [budget_le (n:=i) (m:=m+24) ha (by omega), budget_nonneg i ha]
  obtain ⟨R,hr,ho,hd,hf⟩ := middle _ h.proj hx v le w
  refine ⟨R, hr, Real.sqrt_le_iff.mpr ⟨budget_nonneg _ ha,hf.trans (cut_bound _ hj)⟩,?_,?_⟩
  · have q := (h.mass.shift (i:=9) (j:=k) le_rfl).recut ho
    rwa [two_mul,budget_double] at q
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ budget (l+1) (hsNorm P) := by
      apply hd.trans
      rw [← mul_assoc]
      exact budget_scale (m:=12) ha (by norm_num) (by omega)
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

#print axioms Schedule.advance
variable [NeZero d]

theorem Schedule.rounds (h : Schedule B n P Q (9*k) i (m+45+k) (m/2+12+k))
    (hn : n = 2^18) (hm : m ≤ 122) (hk : k ≤ 5)
    (hi : m/2+40 ≤ i) (hu : i ≤ m+9) (hd : m+9 < i+2^k) :
    ∃ R, Schedule B n P R 0 (m+9) (m+45) (m/2+12) := by
  induction k generalizing i Q with
  | zero =>
    rw [pow_zero] at hd
    have ke : i = m+9 := by omega
    subst i
    exact ⟨Q,h⟩
  | succ k ih =>
    rw [pow_succ] at hd
    rw [Nat.mul_succ,Nat.add_comm (9*k),← Nat.add_assoc,← Nat.add_assoc] at h
    let j := (i+m+10)/2
    obtain ⟨R,w⟩ := h.advance (j:=j) hn hm hi hu (by omega) (by omega) (by unfold j; omega)
    exact ih w (by omega) (by unfold j; omega) (by unfold j; omega) (by unfold j; omega)

theorem Schedule.all
    (h : Schedule B (2^18) P P (9*5) (m/2+40) (m+45+5) (m/2+12+5))
    (hl : 64 ≤ m) (hm : m ≤ 122) :
    ∃ R, Schedule B (2^18) P R 0 (m+9) (m+45) (m/2+12) :=
  h.rounds rfl hm le_rfl le_rfl (by omega) (by norm_num; omega)

#print axioms Schedule.rounds
#print axioms Schedule.all
end MIPStar.Connes.Hinge
