import Connes.Phase3Obstruction.SundialTest

/-! Add exactly one family of probes to the Solar reserve, evaluated
after the final rotation. Keep the previous cost at every internal step. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen.Paid
open Solar.Paid (first firstPos last lastPos)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 730000
set_option maxRecDepth 12000
noncomputable section
variable {d n k q w : ℕ} {B : Base d} {X Y : CMatrix d} {a h b : ℝ}

def audit (B : Base d) (n k : ℕ) : Charge d :=
  (1/1024:ℝ) • (extras B).comp
    ((rotateMap B.r * Weighted.block B n ^ k).restrictScalars ℝ)

def reserve (B : Base d) (n k : ℕ) : Charge d :=
  Solar.Paid.reserve B n k + audit B n k

theorem auditEq (B : Base d) (n k : ℕ) (X : CMatrix d) :
    audit B n k X = 1/1024*extras B (rotateMap B.r ((Weighted.block B n ^ k) X)) := rfl

theorem reserveStep (B : Base d) (n k : ℕ) (X : CMatrix d) :
    reserve B n (k+1) X =
      levelFee (k+1)*first B n X +
      levelFee k*last B n (Weighted.block B n X) +
      reserve B n k (Weighted.block B n X) := by
  rw [reserve,reserve,LinearMap.add_apply,LinearMap.add_apply,Solar.Paid.reserveStep,
      auditEq,auditEq,pow_succ,Module.End.mul_apply]
  ring

structure Saved (B : Base d) (n k q : ℕ) (a h : ℝ) (X : CMatrix d) : Prop where
  pos : 0 ≤ h
  cap : (q*h)^2 + reserve B n k X + k*a^2 ≤ (q*a)^2

variable [NeZero d]

theorem reservePos (B : Base d) (n k : ℕ) (hp : 0 ≤ X) : 0 ≤ reserve B n k X := by
  rw [reserve,LinearMap.add_apply,auditEq]
  exact add_nonneg (Solar.Paid.reservePos B n k hp)
    (mul_nonneg (by norm_num) (extras_pos B ((sound_rotate _).pos (((sound_block B n).pow k).pos hp))))

theorem Saved.bound (s : Saved B n k q a h X) (hp : 0 ≤ X) (hq : 1 ≤ q)
    (ha : 0 ≤ a) : h ≤ a := by
  have p : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ p).mp
  apply (sq_le_sq₀ (mul_nonneg p.le s.pos) (by positivity)).mp
  linarith only [s.cap,reservePos B n k hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg a)]


#print axioms Saved.bound
end
end MIPStar.Connes.Phase3Obstruction.Lumen.Paid

namespace MIPStar.Connes.Phase3Obstruction.Lumen.Paid
open Solar.Paid (first firstPos last lastPos)
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ}

structure State (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  paid : ∃ v : ℝ, Saved B n k q (budget r (hsNorm P)) v Q ∧
    Real.sqrt (cost B.G Q) ≤ e*v
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)


end MIPStar.Connes.Phase3Obstruction.Lumen.Paid

namespace MIPStar.Connes.Phase3Obstruction.Lumen.Paid

open Credit (levelLess atLevel)
open Solar.Paid (first firstPos last lastPos)
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 830000
set_option maxRecDepth 14000
variable {d n k q : ℕ} [NeZero d] {B : Base d} {X Y : CMatrix d} {a h : ℝ}

theorem consume (s : Saved B n (k+1) q a h X)
    (hp : 0 ≤ X) (hq : 1 ≤ q) :
    ∃ t r : ℝ, 0 ≤ t ∧ h ≤ r ∧ t ≤ r ∧ r^2 = h^2+t^2 ∧
      a ≤ (level (k+1):ℝ)*q*t ∧ Solar.Paid.first B n X + last B n (Weighted.block B n X) + a^2 ≤ ((level (k+1):ℝ)*q*t)^2 ∧
      Saved B n k q a r (Weighted.block B n X) := by
  let F := Solar.Paid.first B n X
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
  refine ⟨t,r,ht,rh,rt,w,?_,?_,ht.trans rt,?_⟩
  · rw [mul_assoc,eq]
    exact (Real.le_sqrt_of_sq_le (by linarith only [z] : a^2 ≤ C+a^2)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast levelOne (k+1)))
  · rw [mul_assoc]
    apply atLevel
    have u' := mul_le_mul_of_nonneg_right (levelLess k) v
    change levelFee (k+1)*(F+L+a^2) ≤ (q*t)^2
    unfold C at e
    linarith only [e,u',mul_le_mul_of_nonneg_right (levelBase (k+1)).2 (sq_nonneg a)]
  · have b := s.cap
    rw [reserveStep,Nat.cast_succ] at b
    unfold C F L at e
    linarith only [b,e,congrArg (fun x : ℝ => q^2*x) w]

#print axioms consume
end MIPStar.Connes.Phase3Obstruction.Lumen.Paid
