import Connes.Phase3Obstruction.Pump
import Deprecated.Connes.Phase3Obstruction.Fund

/-! Declarations formerly in `Connes.Phase3Obstruction.Pump` that no main theorem uses. -/

/-! The split charge supplies the same heat contracts and cycles.
The estimates follow HingeRoot, HingeStep, and HingeRun. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 230000
set_option maxRecDepth 12000
variable {d n k m h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {X Z : CMatrix d} {B : Base d} {a q : ℝ}

theorem payContract {m : ℕ} {a : ℝ} (hn : n = 2^18) (hm : m ≤ 214) (J : Charge d) (hJ : ∀ {X}, 0 ≤ X → 0 ≤ J X)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y}, 0 ≤ Y → Y ≤ 1 → Accel.Gap U (512*Real.sqrt (J Y)) Y)
    (hf : ∑ i : Fin (n+1), evaluate J (heat U i.val X) ≤ (budget m a)^2) :
    Contract U n (budget m a) X := by
  let f (i : ℕ) := 512 * Real.sqrt (evaluate J (heat U i X))
  have p (i : ℕ) := (Weighted.sound_heat U i).pos hp
  have hs (i : ℕ) : 0 ≤ evaluate J (heat U i X) := hJ (p i)
  have l : Fees U X n f := fun i _ =>
    ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),h (p i) ((Weighted.sound_heat U i).le_one hu)⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => evaluate J (heat U i X)),sum_range_succ] at hf
  have ht : ∑ i ∈ range n, evaluate J (heat U i X) ≤ (budget m a)^2 :=
    (le_add_of_nonneg_right (hs n)).trans hf
  have b : ∑ i ∈ range n, (f i)^2 ≤ 2^18*(budget m a)^2 := by
    have eq (i : ℕ) : (f i)^2 = 512^2 * evaluate J (heat U i X) := by
      unfold f
      rw [mul_pow,Real.sq_sqrt (hs i)]
    simp only [eq,← mul_sum]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
  refine ⟨Hinge.short hn l (budget_nonneg _ ha) b,Hinge.root hn l (budget_nonneg _ ha) ?_ b⟩
  have h0 : cost U X ≤ (2*a)^2 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      (pow_le_pow_left₀ (hsNorm_nonneg _) hx 2)
  apply (mul_le_mul_of_nonneg_left h0 (tiny_pos _).le).trans
  rw [budget_sq,show tiny 430 * (2*a)^2 = 2^2 * budget 430 (a^2) by rw [Weighted.budget]; ring]
  exact budget_shift (sq_nonneg _) (by omega)

theorem Funds.here (u : Funds B n k q X) (j : Slot) :
    slotPrice B n j X ≤ q^2 := by
  simpa only [pow_zero,Module.End.one_apply] using u 0 (Nat.zero_le _) j

theorem Funds.tip (u : Funds B n k q X) (hq : 0 ≤ q) (hp : 0 ≤ X) (hu : X ≤ 1)
    (j : Fin 2) :
    Passed (track B (0,tipTime n j) X) (8*q) (smallTest B) := by
  have a := u.here (.inr (.inr j))
  rw [slotTip] at a
  have w := sound_track B (0,tipTime n j)
  apply extras_bound B (w.pos hp) (w.le_one hu) (by positivity)
  linarith only [a]

theorem Funds.begin (u : Funds B n k q X) (hq : 0 ≤ q) (hp : 0 ≤ X) (hu : X ≤ 1) :
    Passed X (8*q) (smallTest B) := by
  have t := u.tip hq hp hu 0
  rw [tipTime,if_pos rfl,track_zero] at t
  exact t

theorem Funds.track (u : Funds B n k q X) (i : Fin 3) :
    (∑ t : Fin (n+1), evaluate (lanePrice B i) (Weighted.track B (i,t) X)) ≤ q^2 := by
  have p := u.here (.inl i)
  rw [slotLane] at p
  exact p

theorem Funds.moved (u : Funds B n k q X) (i : Fin 4) :
    (∑ t : Fin (n+1), evaluate (lampPrice B)
      (heat B.powers t.val (act (out B i) X))) ≤ q^2 := by
  have p := u.here (.inr (.inl i))
  rw [slotMove] at p
  change (∑ t : Fin (n+1), evaluate (lampPrice B) (probeAt B n 0 i t X)) ≤ _ at p
  simp only [probeAt,pow_zero,Module.End.mul_apply,Module.End.one_apply] at p
  exact p

theorem Funds.cycle (u : Funds B n k (budget m a) Z)
    (hn : n = 2^18) (hm : m ≤ 214) (hk : 1 ≤ k) (ha : 0 ≤ a)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*a) :
    Cycle B n (budget m a) Z := by
  have w := sound_block B n
  have b := sound_mid B n
  have v : Funds B n 0 (budget m a) (Weighted.block B n Z) := by
    have p := u.shift (i:=1) (l:=0) hk
    rwa [pow_one] at p
  have h₀ := budget_nonneg m ha
  have f₀ := u.track 0
  have f₁ := u.track 1
  have f₂ := u.track 2
  have g := v.track 1
  have r : Contract B.shears n (budget m a) Z :=
    payContract (U:=B.shears) (X:=Z) hn hm (shearPrice B) (shearPositive B) ha hx hp hu (shearLocal B) f₀
  have t := v.begin h₀ (w.pos hp) (w.le_one hu)
  refine ⟨h₀,
    payContract (U:=B.powers) hn hm (lampPrice B) (lampPositive B) ha hx hp hu (lampLocal B) f₁,r,
    payContract (U:=B.powers) (X:=mid B n Z) hn hm (lampPrice B) (lampPositive B) ha ((b.hs Z).trans hx) (b.pos hp)
      (b.le_one hu) (lampLocal B) f₂,
    payContract (U:=B.powers) (X:=Weighted.block B n Z) hn hm (lampPrice B) (lampPositive B) ha ((w.hs Z).trans hx) (w.pos hp)
      (w.le_one hu) (lampLocal B) g,?_,?_,fun i => t (.inr (.inl i)),(w.pos hp).isSelfAdjoint⟩
  · intro i
    have z := (sound_act (out B i)).mult w
    have p := v.moved i
    exact payContract (U:=B.powers) (X:=act (out B i) (Weighted.block B n Z)) hn hm (lampPrice B) (lampPositive B) ha ((z.hs Z).trans hx) (z.pos hp)
      (z.le_one hu) (lampLocal B) p
  · have th := u.tip h₀ hp hu 1
    have le : 8*budget m a ≤ 17*budget m a := by linarith only [h₀]
    exact turn_other (B:=B) (fun i => th (.inl i))
      ((sound_heat B.shears n).pos hp).isSelfAdjoint le r.close

theorem Funds.run (u : Funds B n k (budget m a) Z)
    (hn : n = 2^18) (hm : m ≤ 214) (ha : 0 ≤ a)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*a) :
    Run B n k (budget m a) Z := by
  intro i hi
  have b := (sound_block B n).pow i
  exact (u.shift (i:=i) (l:=1) (by omega)).cycle hn hm le_rfl ha
    (b.pos hp) (b.le_one hu) ((b.hs Z).trans hx)

#print axioms Funds.run
end MIPStar.Connes.Phase3Obstruction
