import scratch.connes.Weighted.Block

/-! Keep the total cost on each heat path. Restriction to future
blocks and recutting preserve this bound independently of the number
of intermediate matrices. -/
namespace MIPStar.Connes.Accel

open AltPort Crown Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k i : ℕ} {B : Base d} {X Y : CMatrix d} {e : ℝ}

def total (B : Base d) (X : CMatrix d) :=
  ∑ s, price (tests B s).1 (tests B s).2 X

theorem total_pos (B : Base d) (hx : 0 ≤ X) : 0 ≤ total B X :=
  sum_nonneg fun _ _ => price_nonneg _ _ hx

theorem total_tested (B : Base d) (hx : 0 ≤ X) (hu : X ≤ 1) :
    Tested B X (Real.sqrt (total B X)) := by
  apply tested_iff.mpr
  intro s
  refine (sq_le_sq₀ (hsNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (total_pos B hx)]
  have v := single_le_sum
    (f:=fun j => price (tests B j).1 (tests B j).2 X)
    (fun j _ => price_nonneg (tests B j).1 (tests B j).2 hx) (mem_univ s)
  exact (sq_le_price (tests B s).1 (tests B s).2 hx hu).trans v

theorem total_mono (B : Base d) (h : Y ≤ (4:ℝ) • X) : total B Y ≤ 4 * total B X := by
  rw [total,total,mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [map_smul,smul_eq_mul] using price_mono (tests B i).1 (tests B i).2 h

def Mass (B : Base d) (n k : ℕ) (e : ℝ) (X : CMatrix d) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ j : Fin 3, (∑ t : Fin (n+1),
    total B (track B (j,t) ((Weighted.block B n ^ i) X))) ≤ e^2

variable [NeZero d]

theorem mass_of_charge (hx : 0 ≤ X) (h : charge B n k X ≤ e^2) :
    Mass B n k e X := by
  intro i hi j
  rw [charge_eq] at h
  simp only [Place,Track,Fintype.sum_prod_type,checkPrice_eq] at h
  let f (m : Fin (k+1)) (a : Fin 3) := ∑ t : Fin (n+1),
    total B (track B (a,t) ((Weighted.block B n ^ m.val) X))
  have hf : ∀ m a, 0 ≤ f m a := fun m a => sum_nonneg fun t _ =>
    total_pos _ ((sound_track B (a,t)).pos (((sound_block B n).pow m.val).pos hx))
  let m : Fin (k+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact (single_le_sum (f:=f m) (fun a _ => hf m a) (mem_univ j)).trans
    ((single_le_sum (f:=fun b => ∑ a, f b a) (fun b _ => sum_nonneg fun a _ => hf b a)
      (mem_univ m)).trans h)

namespace Mass

omit [NeZero d] in
theorem mono (h : Mass B n k e X) (hi : i ≤ k) {a : ℝ} (he : 0 ≤ e) (ha : e ≤ a) :
    Mass B n i a X :=
  fun l hl j => (h l (hl.trans hi) j).trans (pow_le_pow_left₀ he ha _)

omit [NeZero d] in
theorem shift (h : Mass B n k e X) {j : ℕ} (hi : i+j ≤ k) :
    Mass B n j e ((Weighted.block B n ^ i) X) := by
  intro t ht u
  have v := h (t+i) (by omega) u
  rwa [pow_add,Module.End.mul_apply] at v

theorem paid (h : Mass B n k e X) (hx : 0 ≤ X) : Paid B n k e X := by
  rintro i hi ⟨j,t⟩ s
  have p (r : Fin (n+1)) := (sound_track B (j,r)).pos (((sound_block B n).pow i).pos hx)
  exact (single_le_sum (f:=fun a => price (tests B a).1 (tests B a).2 _)
    (fun _ _ => price_nonneg _ _ (p t)) (mem_univ s)).trans
      ((single_le_sum (fun r _ => total_pos B (p r)) (mem_univ t)).trans (h i hi j))

theorem recut (h : Mass B n k e X) (hy : Y ≤ (4:ℝ) • X) : Mass B n k (2*e) Y := by
  intro i hi j
  apply le_trans _ ((mul_le_mul_of_nonneg_left (h i hi j)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  apply total_mono
  have m := ((sound_track B (j,t)).mult ((sound_block B n).pow i)).mono hy
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at m
  exact m

end Mass
#print axioms mass_of_charge
#print axioms Mass.recut
end
end MIPStar.Connes.Accel
