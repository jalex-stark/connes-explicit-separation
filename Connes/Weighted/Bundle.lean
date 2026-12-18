module

public import Connes.Weighted.Itinerary

@[expose] public section
/-! Sum of the price functionals on all trajectories. A single bound
on this functional pays for all future comparisons. -/
namespace MIPStar.Connes.Weighted
open Crown ThomGame.Analysis Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {d n k i : ℕ} {B : Base d} {D X : CMatrix d} {ε e : ℝ}

def charge (B : Base d) (n k : ℕ) : CMatrix d →ₗ[ℝ] ℝ :=
  ∑ w : Place n k, checkPrice B w

theorem charge_eq (B : Base d) (n k : ℕ) (X : CMatrix d) :
    charge B n k X = ∑ w : Place n k, checkPrice B w X := by
  rw [charge, LinearMap.sum_apply]

theorem check_nonneg [NeZero d] (B : Base d) (w : Place n k)
    (hx : 0 ≤ X) : 0 ≤ checkPrice B w X := by
  rw [checkPrice_eq]
  exact price_nonneg _ _ ((sound_track _ _).pos (((sound_block B n).pow _).pos hx))

theorem charge_nonneg [NeZero d] (B : Base d) (n k : ℕ) (hx : 0 ≤ X) :
    0 ≤ charge B n k X := by
  rw [charge_eq]
  exact sum_nonneg fun w _ => check_nonneg B w hx

theorem Basic.charge_bound (h : Basic B D ε) (hn : n ≤ 2^26) (hk : k ≤ 2^14)
    (hd : IsSelfAdjoint D) (he : ε ≤ tiny 5585) :
    charge B n k (D^2) ≤ tiny 10980 := by
  have v : 2^54 * ε ≤ tiny 5531 :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by decide))
  have u : (2^54 * ε)^2 ≤ tiny (5531*2) :=
    (pow_le_pow_left₀ (mul_nonneg (by positivity) h.pos) v _).trans_eq (tiny_pow _ _)
  have c : (Fintype.card (Place n k) : ℝ) ≤ 2^69 := by exact_mod_cast place_card hn hk
  rw [charge_eq]
  calc
    _ ≤ ∑ _w : Place n k, tiny (5531*2) :=
      sum_le_sum fun w _ => (h.check_bound hn hk hd w).trans u
    _ = (Fintype.card (Place n k) : ℝ) * tiny (5531*2) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ tiny 10980 :=
      (mul_le_mul_of_nonneg_right c (tiny_pos _).le).trans (tiny_mul (by decide))

/-- A budget on all intermediate matrices during the next k blocks. -/
def Paid (B : Base d) (n k : ℕ) (e : ℝ) (X : CMatrix d) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ (j : Track n) (s : Slot),
    price (tests B s).1 (tests B s).2 (track B j ((block B n ^ i) X)) ≤ e^2

theorem paid_of_charge [NeZero d] (hx : 0 ≤ X) (h : charge B n k X ≤ e^2) :
    Paid B n k e X := by
  intro i hi j s
  rw [charge_eq] at h
  let w : Place n k := (⟨i,Nat.lt_succ_of_le hi⟩, j,s)
  exact (single_le_sum (f:=fun v => checkPrice B v X) (fun v _ => check_nonneg B v hx)
    (mem_univ w)).trans h

theorem Paid.mono (h : Paid B n k e X) (hi : i ≤ k) {f : ℝ} (he : 0 ≤ e) (hf : e ≤ f) :
    Paid B n i f X :=
  fun j hj u s => (h j (hj.trans hi) u s).trans (pow_le_pow_left₀ he hf _)

theorem Paid.shift (h : Paid B n k e X) {j : ℕ} (hi : i+j ≤ k) :
    Paid B n j e ((block B n ^ i) X) := by
  intro t ht u s
  have v := h (t+i) (by omega) u s
  rwa [pow_add, Module.End.mul_apply] at v

theorem Paid.tested (h : Paid B n k e X) (j : Track n) (he : 0 ≤ e)
    (hx : 0 ≤ track B j X) (hu : track B j X ≤ 1) : Tested B (track B j X) e := by
  apply tested_iff.mpr
  intro s
  have v := h 0 (Nat.zero_le _) j s
  rw [pow_zero, Module.End.one_apply] at v
  exact (sq_le_sq₀ (hsNorm_nonneg _) he).mp ((sq_le_price _ _ hx hu).trans v)

theorem Paid.recut [NeZero d] (h : Paid B n k e X) {Y : CMatrix d} (hy : Y ≤ (4:ℝ) • X) :
    Paid B n k (2*e) Y := by
  intro i hi j s
  have m := ((sound_track B j).mult ((sound_block B n).pow i)).mono hy
  apply (price_mono _ _ m).trans
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul, map_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (h i hi j s) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

#print axioms Basic.charge_bound
#print axioms paid_of_charge
#print axioms Paid.recut
end
end MIPStar.Connes.Weighted
