import Connes.Phase3Obstruction.Thin

/-!
Each cycle needs a shear estimate at one starting point, a lamp
estimate at six starting points (two original and four translated),
and the remaining tests only at the start and the end of the shear.
A positive linear functional keeps their charges separate.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 120000
set_option maxRecDepth 12000
noncomputable section

variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

abbrev Charge (d : ℕ) := CMatrix d →ₗ[ℝ] ℝ

abbrev Slot := Fin 3 ⊕ Fin 4 ⊕ Fin 2

def shearPrice (B : Base d) : Charge d := (1/2:ℝ) • toll B.shears

def lanePrice (B : Base d) (j : Fin 3) : Charge d :=
  if j = 0 then shearPrice B else lampPrice B

def tipTime (n : ℕ) (j : Fin 2) : Fin (n+1) := if j = 0 then 0 else Fin.last n

def slotPrice (B : Base d) (n : ℕ) : Slot → Charge d
  | .inl j => ∑ t : Fin (n+1), (lanePrice B j).comp ((track B (j,t)).restrictScalars ℝ)
  | .inr (.inl j) => ∑ t : Fin (n+1),
      (lampPrice B).comp ((probeAt B n 0 j t).restrictScalars ℝ)
  | .inr (.inr j) => (1/64:ℝ) • (extras B).comp
      ((track B (0,tipTime n j)).restrictScalars ℝ)

theorem evalCharge (J : Charge d) (F : Chan d) (X : CMatrix d) :
    (J.comp (F.restrictScalars ℝ)) X = J (F X) := rfl

attribute [local irreducible] lampPrice

theorem slotLane (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 3) :
    slotPrice B n (.inl j) X =
      ∑ t : Fin (n+1), lanePrice B j (track B (j,t) X) := by
  rw [slotPrice,LinearMap.sum_apply]
  exact sum_congr rfl fun _ _ => evalCharge _ _ _

theorem slotMove (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 4) :
    slotPrice B n (.inr (.inl j)) X =
      ∑ t : Fin (n+1), lampPrice B (probeAt B n 0 j t X) := by
  rw [slotPrice,LinearMap.sum_apply]
  exact sum_congr rfl fun _ _ => evalCharge _ _ _

theorem slotTip (B : Base d) (X : CMatrix d) (n : ℕ) (j : Fin 2) :
    slotPrice B n (.inr (.inr j)) X = 1/64 * extras B (track B (0,tipTime n j) X) := rfl

def gross (B : Base d) (n k : ℕ) : Charge d :=
  ∑ i : Fin (k+1), ∑ j : Slot, (slotPrice B n j).comp
    ((Weighted.block B n ^ i.val).restrictScalars ℝ)

theorem grossEq (B : Base d) (n k : ℕ) (X : CMatrix d) :
    gross B n k X = ∑ i : Fin (k+1), ∑ j : Slot,
      slotPrice B n j ((Weighted.block B n ^ i.val) X) := by
  simp only [gross,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply]

def Funds (B : Base d) (n k : ℕ) (q : ℝ) (X : CMatrix d) : Prop :=
  ∀ i ≤ k, ∀ j : Slot, slotPrice B n j ((Weighted.block B n ^ i) X) ≤ q^2

variable {B : Base d}

theorem Funds.shift (h : Funds B n k q X) {l : ℕ} (hi : i+l ≤ k) :
    Funds B n l q ((Weighted.block B n ^ i) X) := by
  intro t ht j
  have m := h (t+i) (by omega) j
  rwa [pow_add,Module.End.mul_apply] at m

theorem shearPositive (B : Base d) (hp : 0 ≤ X) : 0 ≤ shearPrice B X :=
  mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (toll_pos _ hp)

theorem shearLocal (B : Base d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Accel.Gap B.shears (512 * Real.sqrt (shearPrice B X)) X := by
  rw [Accel.Gap,mul_pow,Real.sq_sqrt (shearPositive B hp)]
  change _ ≤ _ + 512^2 * (1/2 * toll B.shears X)
  linarith only [shear_mean B.shears hp hu]

variable [NeZero d]

theorem slotPositive (B : Base d) (n : ℕ) (j : Slot) (hp : 0 ≤ X) :
    0 ≤ slotPrice B n j X := by
  rcases j with (j|j|j)
  · rw [slotLane]
    apply sum_nonneg
    intro t _
    have u := (sound_track B (j,t)).pos hp
    unfold lanePrice
    split
    · exact shearPositive B u
    · exact lampPositive B u
  · rw [slotMove]
    exact sum_nonneg fun t _ => lampPositive B ((sound_probe _ _ _ _ _).pos hp)
  · rw [slotTip]
    exact mul_nonneg (by norm_num) (extras_pos B ((sound_track _ _).pos hp))

theorem grossPositive (B : Base d) (n k : ℕ) (hp : 0 ≤ X) : 0 ≤ gross B n k X := by
  rw [grossEq]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    slotPositive B n j (((sound_block B n).pow i.val).pos hp)

theorem fundsOfGross (hp : 0 ≤ X) (h : gross B n k X ≤ q^2) : Funds B n k q X := by
  rw [grossEq] at h
  intro i hi j
  let t : Fin (k+1) := ⟨i,by omega⟩
  let f (a : Fin (k+1)) (b : Slot) := slotPrice B n b ((Weighted.block B n ^ a.val) X)
  have hf (a b) : 0 ≤ f a b := slotPositive B n b (((sound_block B n).pow a.val).pos hp)
  exact (single_le_sum (f:=f t) (fun b _ => hf t b) (mem_univ j)).trans
    ((single_le_sum (f:=fun a => ∑ b, f a b)
      (fun a _ => sum_nonneg fun b _ => hf a b) (mem_univ t)).trans h)

theorem Funds.recut (h : Funds B n k q X) (hy : Y ≤ (3:ℝ) • X) (hv : 3*q^2 ≤ v^2) :
    Funds B n k v Y := by
  intro i hi j
  have t := ((sound_block B n).pow i).mono hy
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at t
  have e := slotPositive B n j (sub_nonneg.mpr t)
  rw [map_sub,map_smul,smul_eq_mul] at e
  exact (sub_nonneg.mp e).trans ((mul_le_mul_of_nonneg_left (h i hi j) (by norm_num)).trans hv)

#print axioms fundsOfGross
#print axioms Funds.recut
end
end MIPStar.Connes.Phase3Obstruction
