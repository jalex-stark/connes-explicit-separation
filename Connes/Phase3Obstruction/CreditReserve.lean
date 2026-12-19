import Connes.Phase3Obstruction.CreditEntries

/-! A linear functional for charges not yet used. The first charge
at the present point and the last charge at the next point together
pay for one step. The remaining functional is exactly the one for
the shorter path. -/
namespace MIPStar.Connes.Phase3Obstruction.Credit
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 730000
set_option maxRecDepth 12000
noncomputable section
variable {d n k q w : ℕ} {B : Base d} {X Y : CMatrix d} {a h b : ℝ}

def reserve (B : Base d) (n : ℕ) : ℕ → Charge d
  | 0 => first B n
  | k+1 => levelFee (k+1) • first B n +
    (levelFee k • last B n + reserve B n k).comp ((Weighted.block B n).restrictScalars ℝ)

theorem reserveStep (B : Base d) (n k : ℕ) (X : CMatrix d) :
    reserve B n (k+1) X =
      levelFee (k+1)*first B n X +
      levelFee k*last B n (Weighted.block B n X) +
      reserve B n k (Weighted.block B n X) := by
  rw [reserve]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,
    LinearMap.restrictScalars_apply,add_assoc]

structure Saved (B : Base d) (n k q : ℕ) (a h : ℝ) (X : CMatrix d) : Prop where
  pos : 0 ≤ h
  cap : (q*h)^2 + reserve B n k X + k*a^2 ≤ (q*a)^2

variable [NeZero d]

theorem reservePos (B : Base d) (n k : ℕ) (hp : 0 ≤ X) : 0 ≤ reserve B n k X := by
  induction k generalizing X with
  | zero => exact firstPos B n hp
  | succ k ih =>
    rw [reserveStep]
    have hy := (sound_block B n).pos hp
    exact add_nonneg (add_nonneg (mul_nonneg (levelBase _).1 (firstPos B n hp))
      (mul_nonneg (levelBase _).1 (lastPos B n hy))) (ih hy)

theorem Saved.bound (s : Saved B n k q a h X) (hp : 0 ≤ X) (hq : 1 ≤ q)
    (ha : 0 ≤ a) : h ≤ a := by
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ p).mp
  apply (sq_le_sq₀ (mul_nonneg p.le s.pos) (by positivity)).mp
  linarith only [s.cap,reservePos B n k hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg a)]

theorem Saved.transfer (s : Saved B n k q a h X) (hy : b • Y ≤ X) (hb : 0 < b) (j : b ≤ 1)
    (hw : (q:ℝ)^2 ≤ b*w^2) (hx : 0 ≤ X) (hq : 1 ≤ q) (ha : 0 ≤ a) :
    Saved B n k w a h Y := by
  have u := reservePos B n k (sub_nonneg.mpr hy)
  rw [map_sub,map_smul,smul_eq_mul] at u
  have v := pow_le_pow_left₀ s.pos (s.bound hx hq ha) 2
  refine ⟨s.pos,(mul_le_mul_iff_right₀ hb).mp ?_⟩
  linarith only [u,s.cap,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr v),
    mul_le_mul_of_nonneg_right j (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg a))]

omit [NeZero d] in
theorem levelLess (k : ℕ) : levelFee (k+1) ≤ levelFee k := by
  unfold levelFee
  exact one_div_le_one_div_of_le (pow_pos (levelPos k) _)
    (pow_le_pow_left₀ (levelPos k).le (Nat.cast_le.mpr (levelMono (Nat.le_succ _))) _)

omit [NeZero d] in
theorem atLevel {z r : ℝ} (h : levelFee k * z ≤ r^2) : z ≤ (level k*r)^2 := by
  unfold levelFee at h
  rw [one_div,inv_mul_eq_div] at h
  rw [mul_pow,mul_comm]
  exact (div_le_iff₀ (pow_pos (levelPos k) 2)).mp h

theorem Saved.consume (s : Saved B n (k+1) q a h X)
    (hp : 0 ≤ X) (hq : 1 ≤ q) (ha : 0 ≤ a) :
    ∃ t r : ℝ, 0 ≤ t ∧ h ≤ r ∧ t ≤ r ∧ r^2 = h^2+t^2 ∧
      a ≤ (level (k+1):ℝ)*q*t ∧ first B n X ≤ ((level (k+1):ℝ)*q*t)^2 ∧
      last B n (Weighted.block B n X) ≤ ((level (k+1):ℝ)*q*t)^2 ∧
      Saved B n k q a r (Weighted.block B n X) := by
  let F := first B n X
  let L := last B n (Weighted.block B n X)
  have u : 0 ≤ F := firstPos B n hp
  have v : 0 ≤ L := lastPos B n ((sound_block B n).pos hp)
  let C := levelFee (k+1)*F+levelFee k*L
  have g := mul_nonneg (levelBase (k+1)).1 u
  have l := mul_nonneg (levelBase k).1 v
  have z : 0 ≤ C := add_nonneg g l
  have pq : 0 < (q:ℝ) := by exact_mod_cast hq
  let t := Real.sqrt (C+a^2)/q
  have ht : 0 ≤ t := by unfold t; positivity
  have eq : q*t = Real.sqrt (C+a^2) := by unfold t; field_simp
  have e : (q*t)^2 = C+a^2 := by rw [eq,Real.sq_sqrt (by positivity)]
  let r := Real.sqrt (h^2+t^2)
  have w : r^2 = h^2+t^2 := Real.sq_sqrt (by positivity)
  have rt : t ≤ r := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg h])
  have rh : h ≤ r := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg t])
  refine ⟨t,r,ht,rh,rt,w,?_,?_,?_,ht.trans rt,?_⟩
  · rw [mul_assoc,eq]
    exact (Real.le_sqrt_of_sq_le (by linarith only [z] : a^2 ≤ C+a^2)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast levelOne (k+1)))
  · rw [mul_assoc]
    apply atLevel
    unfold C F at e
    linarith only [e,l,sq_nonneg a]
  · rw [mul_assoc]
    apply atLevel
    have u' := mul_le_mul_of_nonneg_right (levelLess k) v
    unfold C L at e
    unfold L at u'
    linarith only [e,u',g,sq_nonneg a]
  · have b := s.cap
    rw [reserveStep,Nat.cast_succ] at b
    unfold C F L at e
    linarith only [b,e,congrArg (fun x : ℝ => q^2*x) w]

#print axioms Saved.consume
#print axioms Saved.transfer
end
end MIPStar.Connes.Phase3Obstruction.Credit
