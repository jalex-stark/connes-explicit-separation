module

public import Connes.Weighted.Drain
public import Connes.Weighted.Middle
public import Connes.Weighted.Select

@[expose] public section
/-! One phase of smoothing and recutting. The same initial norm is
used for each subsequent stage, so that no rank lower bound is needed
during the iteration. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n k i j m l : ℕ} {a : ℝ} {B : Base d} {P Q : CMatrix d}

theorem hs_triangle (P Q : CMatrix d) : hsNorm Q ≤ hsNorm P + hsNorm (P-Q) := by
  have h := hsNorm_add_le P (Q-P)
  rwa [show P + (Q-P) = Q by abel, hsNorm_sub_comm] at h

structure Stage (B : Base d) (n : ℕ) (P Q : CMatrix d) (k i m l : ℕ) : Prop where
  proj : IsStarProjection Q
  energy : Real.sqrt (cost B.G Q) ≤ budget i (hsNorm P)
  paid : Paid B n k (budget m (hsNorm P)) Q
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

theorem Stage.size (h : Stage B n P Q k i m l) :
    hsNorm Q ≤ 2 * hsNorm P := by
  rw [two_mul]
  exact (hs_triangle P Q).trans (add_le_add_right
    (h.near.trans (budget_self _ (hsNorm_nonneg _))) _)

theorem next_cost (a : ℝ) (hj : 2*j+5 ≤ 5310+(i-24)) :
    32 * budget 5310 a * budget (i-24) a ≤ (budget j a)^2 := by
  rw [mul_assoc, budget_mul, budget_sq, ← pow_two]
  exact budget_scale (m:=5) (sq_nonneg _) (by norm_num) (by omega)

theorem Stage.next [NeZero d] (h : Stage B n P Q (4096+k) i (m+1) (l+1))
    (hn : n = 2^26) (hi : 2760 ≤ i) (ht : i ≤ 5310) (hm : 5470 ≤ m)
    (hl : l ≤ 2730) (hj : 2*j+5 ≤ 5310+(i-24)) :
    ∃ R, Stage B n P R k j m l := by
  have ha := hsNorm_nonneg P
  have p := h.paid.mono (Nat.le_add_right 4096 k) (budget_nonneg _ ha)
      (budget_le (n:=5470) ha (by omega))
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  obtain ⟨u,v⟩ := p.drain hn ha h.proj.nonneg hu h.size h.energy (by omega) ht
  have hx := ((sound_block B n).pow 4096).pos h.proj.nonneg
  obtain ⟨R,hr,ho,hd,hc⟩ := middle _ h.proj hx u (budget_le ha (by omega)) v
  refine ⟨R,hr,Real.sqrt_le_iff.mpr ⟨budget_nonneg _ ha, hc.trans (next_cost _ hj)⟩,?_,?_⟩
  · have w := (h.paid.shift (i:=4096) (j:=k) le_rfl).recut ho
    rwa [two_mul, budget_double] at w
  · apply (triangle _ Q _).trans
    have step := hd.trans (budget_scale (k:=l+1) (m:=2) ha (by norm_num) (by omega))
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

#print axioms Stage.next
end MIPStar.Connes.Weighted
