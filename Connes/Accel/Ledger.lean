module

public import Connes.Weighted.Block
public import Connes.Accel.Fee

@[expose] public section
/-! Keep the score cost on each heat path. Restriction to future
blocks and recutting preserve this bound independently of the number
of intermediate matrices. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k i : ℕ} {B : Base d} {X Y : CMatrix d} {e : ℝ}

def scoreAt (B : Base d) (X : CMatrix d) : ℝ := score B X

theorem invoice_at (B : Base d) (n k : ℕ) (X : CMatrix d) :
    invoice B n k X = ∑ s : Stop n k,
      scoreAt B (track B s.2 ((Weighted.block B n ^ s.1.val) X)) :=
  invoice_eq B n k X

theorem score_scale (B : Base d) (X : CMatrix d) :
    score B ((4:ℝ) • X) = 4 * scoreAt B X :=
  map_smul (score B) (4:ℝ) X

theorem score_four (B : Base d) (h : Y ≤ (4:ℝ) • X) : scoreAt B Y ≤ 4*scoreAt B X :=
  (score_mono B h).trans_eq (score_scale B X)

def Ledger (B : Base d) (n k : ℕ) (e : ℝ) (X : CMatrix d) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ j : Fin 3, (∑ t : Fin (n+1),
    scoreAt B (track B (j,t) ((Weighted.block B n ^ i) X))) ≤ e^2

variable [NeZero d]

theorem ledger_of_invoice (hx : 0 ≤ X) (h : invoice B n k X ≤ e^2) :
    Ledger B n k e X := by
  intro i hi j
  rw [invoice_at] at h
  simp only [Stop,Track,Fintype.sum_prod_type] at h
  let f (m : Fin (k+1)) (a : Fin 3) := ∑ t : Fin (n+1),
    scoreAt B (track B (a,t) ((Weighted.block B n ^ m.val) X))
  have hf : ∀ m a, 0 ≤ f m a := fun m a => sum_nonneg fun t _ =>
    score_pos _ ((sound_track B (a,t)).pos (((sound_block B n).pow m.val).pos hx))
  let m : Fin (k+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (single_le_sum (f:=f m) (fun a _ => hf m a) (mem_univ j)).trans
    ((single_le_sum (f:=fun b => ∑ a, f b a) (fun b _ => sum_nonneg fun a _ => hf b a)
      (mem_univ m)).trans h)

namespace Ledger

omit [NeZero d] in
theorem mono (h : Ledger B n k e X) (hi : i ≤ k) {a : ℝ} (he : 0 ≤ e) (ha : e ≤ a) :
    Ledger B n i a X :=
  fun l hl j => (h l (hl.trans hi) j).trans (pow_le_pow_left₀ he ha _)

omit [NeZero d] in
theorem shift (h : Ledger B n k e X) {j : ℕ} (hi : i+j ≤ k) :
    Ledger B n j e ((Weighted.block B n ^ i) X) := by
  intro t ht u
  have v := h (t+i) (by omega) u
  rwa [pow_add,Module.End.mul_apply] at v

theorem at_track (h : Ledger B n k e X) (he : 0 ≤ e)
    (hp : 0 ≤ X) (hu : X ≤ 1) (j : Track n) :
    Passed (track B j X) (8*e) (smallTest B) ∧ IsSelfAdjoint (track B j X) := by
  rcases j with ⟨u,v⟩
  have p := (sound_track B (u,v)).pos hp
  have m := h 0 (Nat.zero_le _) u
  rw [pow_zero,Module.End.one_apply] at m
  have bound : scoreAt B (track B (u,v) X) ≤ e^2 :=
    (single_le_sum (f:=fun r => scoreAt B (track B (u,r) X))
      (fun r _ => score_pos B ((sound_track B (u,r)).pos hp)) (mem_univ v)).trans m
  exact ⟨score_tested B p ((sound_track B (u,v)).le_one hu) he bound, p.isSelfAdjoint⟩

theorem at_start (h : Ledger B n k e X) (he : 0 ≤ e)
    (hp : 0 ≤ X) (hu : X ≤ 1) : Passed X (8*e) (smallTest B) := by
  have v := (h.at_track he hp hu (0,0)).1
  rwa [track_zero] at v

theorem recut (h : Ledger B n k e X) (hy : Y ≤ (4:ℝ) • X) : Ledger B n k (2*e) Y := by
  intro i hi j
  apply le_trans _ ((mul_le_mul_of_nonneg_left (h i hi j)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have m := ((sound_track B (j,t)).mult ((sound_block B n).pow i)).mono hy
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at m
  exact score_four B m

end Ledger
#print axioms ledger_of_invoice
#print axioms Ledger.recut
end
end MIPStar.Connes.Accel
