import Deprecated.Connes.Phase3Obstruction.Pump

/-!
The different paths have different purposes. The final lamp energy is
charged at unit weight. For the fixed point comparison and the four
translated points only a length estimate matters. The shear endpoint
can also tolerate more error.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

def factor : Slot → ℝ
  | .inl j => if j = 0 then 1/36 else if j = 1 then 1/64 else 1
  | .inr (.inl _) => 1/9
  | .inr (.inr j) => if j = 0 then 256 else 1

theorem factorPos (j : Slot) : 0 ≤ factor j := by
  rcases j with (j|j|j)
  · fin_cases j <;> norm_num [factor]
  · norm_num [factor]
  · fin_cases j <;> norm_num [factor]

def cargo (B : Base d) (n k : ℕ) : Charge d :=
  ∑ i : Fin (k+1), ∑ j : Slot, factor j • (slotPrice B n j).comp
    ((Weighted.block B n ^ i.val).restrictScalars ℝ)

theorem cargoEq (B : Base d) (n k : ℕ) (X : CMatrix d) :
    cargo B n k X = ∑ i : Fin (k+1), ∑ j : Slot,
      factor j * slotPrice B n j ((Weighted.block B n ^ i.val) X) := by
  simp only [cargo,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    LinearMap.smul_apply,smul_eq_mul]

def Fleet (B : Base d) (n k : ℕ) (q : ℝ) (X : CMatrix d) : Prop :=
  ∀ i ≤ k, ∀ j : Slot, factor j * slotPrice B n j ((Weighted.block B n ^ i) X) ≤ q^2

variable {B : Base d}

theorem Fleet.shift (h : Fleet B n k q X) {l : ℕ} (hi : i+l ≤ k) :
    Fleet B n l q ((Weighted.block B n ^ i) X) := by
  intro t ht j
  have m := h (t+i) (by omega) j
  rwa [pow_add,Module.End.mul_apply] at m

theorem Fleet.here (u : Fleet B n k q X) (j : Slot) :
    factor j * slotPrice B n j X ≤ q^2 := by
  simpa only [pow_zero,Module.End.one_apply] using u 0 (Nat.zero_le _) j

variable [NeZero d]

theorem cargoPositive (B : Base d) (n k : ℕ) (hp : 0 ≤ X) : 0 ≤ cargo B n k X := by
  rw [cargoEq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (factorPos j) (slotPositive B n j (((sound_block B n).pow i.val).pos hp))

theorem fleetOfCargo (hp : 0 ≤ X) (h : cargo B n k X ≤ q^2) : Fleet B n k q X := by
  rw [cargoEq] at h
  intro i hi j
  let t : Fin (k+1) := ⟨i,by omega⟩
  let f (a : Fin (k+1)) (b : Slot) := factor b * slotPrice B n b ((Weighted.block B n ^ a.val) X)
  have hf (a b) : 0 ≤ f a b :=
    mul_nonneg (factorPos b) (slotPositive B n b (((sound_block B n).pow a.val).pos hp))
  exact (single_le_sum (f:=f t) (fun b _ => hf t b) (mem_univ j)).trans
    ((single_le_sum (f:=fun a => ∑ b, f a b)
      (fun a _ => sum_nonneg fun b _ => hf a b) (mem_univ t)).trans h)

theorem Fleet.recut (h : Fleet B n k q X) (hy : Y ≤ (3:ℝ) • X) (hv : 3*q^2 ≤ v^2) :
    Fleet B n k v Y := by
  intro i hi j
  have t := ((sound_block B n).pow i).mono hy
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at t
  have e := slotPositive B n j (sub_nonneg.mpr t)
  rw [map_sub,map_smul,smul_eq_mul] at e
  linarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mp e) (factorPos j),h i hi j,hv]

theorem Fleet.begin (u : Fleet B n k q X) (hq : 0 ≤ q) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Passed X (q/2) (smallTest B) := by
  have m := u.here (.inr (.inr 0))
  rw [slotTip, factor, if_pos rfl,tipTime,if_pos rfl,track_zero] at m
  apply extras_bound B hp hu (by positivity)
  linarith only [m]

theorem Fleet.tip (u : Fleet B n k q X) (hq : 0 ≤ q) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Passed (heat B.shears n X) (8*q) (smallTest B) := by
  have m := u.here (.inr (.inr 1))
  rw [slotTip, factor, if_neg (by decide : (1:Fin 2) ≠ 0),one_mul] at m
  have w := sound_track B (0,tipTime n 1)
  have t : Passed (track B (0,tipTime n 1) X) (8*q) (smallTest B) := by
    apply extras_bound B (w.pos hp) (w.le_one hu) (by positivity)
    linarith only [m]
  exact t

#print axioms Fleet.recut
#print axioms Fleet.begin
#print axioms Fleet.tip
end
end MIPStar.Connes.Phase3Obstruction
