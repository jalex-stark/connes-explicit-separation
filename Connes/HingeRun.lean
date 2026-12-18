module

public import Connes.HingeStep
public import Connes.CascadeRun

@[expose] public section
/-! HINGE §5. Iterate the cycles. The energy follows a rescaled
Cascade inequality and the movement uses the tighter distance. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n k m : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a : ℝ}

theorem Cycle.next (h : Cycle B n q Z) :
    Real.sqrt (cost B.G (Weighted.block B n Z)) ≤ Real.sqrt (cost B.G Z)/8 + 2^24*q := by
  have p := h.pos
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by
    linarith only [h.gain,sq_nonneg (Real.sqrt (cost B.G Z)/8-2^23*q),
      sq_nonneg q,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) p]⟩

theorem Cycle.motion (h : Cycle B n (budget m a) Z) :
    Cascade.Motion B.G (budget (m+7) a) Z (Weighted.block B n Z) := by
  have p := h.pos
  have t := (reach h.lamp h.root).1
  unfold limit at t
  have u := h.gain
  have e : budget m a = 2^7 * budget (m+7) a := by
    rw [budget,budget,← mul_assoc,tiny_shift]
  rw [e] at p t u
  have v : 0 ≤ budget (m+7) a := by linarith only [p]
  constructor
  · linarith only [t,v,Real.sqrt_nonneg (cost B.G Z)]
  · linarith only [u,mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) v,sq_nonneg (budget (m+7) a)]

def Run (B : Base d) (n k : ℕ) (q : ℝ) (Z : CMatrix d) : Prop :=
  ∀ i < k, Cycle B n q ((Weighted.block B n ^ i) Z)

theorem Run.track (h : Run B n k (budget m a) Z) :
    Cascade.Follows B.G (budget (m+7) a) (fun i => (Weighted.block B n ^ i) Z) k := by
  intro i hi
  dsimp only
  rw [pow_succ',Module.End.mul_apply]
  exact (h i hi).motion

theorem Run.travel (h : Run B n k q Z) :
    hsNorm (Z - (Weighted.block B n ^ k) Z) +
      282*Real.sqrt (cost B.G ((Weighted.block B n ^ k) Z)) ≤
      282*Real.sqrt (cost B.G Z) + k*((20480+282*2^24)*q) := by
  induction k with
  | zero =>
    rw [pow_zero,Module.End.one_apply,sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero]
  | succ k ih =>
    have y := ih fun i hi => h i (by omega)
    have c := h k (by omega)
    have t := (reach c.lamp c.root).1
    unfold limit at t
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ]
    linarith only [t,c.next,y,Real.sqrt_nonneg (cost B.G ((Weighted.block B n ^ k) Z)),
      triangle Z ((Weighted.block B n ^ k) Z) (Weighted.block B n ((Weighted.block B n ^ k) Z))]

theorem Account.run (h : Account B n k (budget m a) Z)
    (hn : n = 2^18) (hm : m ≤ 214) (ha : 0 ≤ a)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*a) :
    Run B n k (budget m a) Z := by
  intro i hi
  have b := (sound_block B n).pow i
  exact (h.shift (i:=i) (j:=1) (by omega)).cycle hn hm le_rfl ha
    (b.pos hp) (b.le_one hu) ((b.hs Z).trans hx)

#print axioms Run.travel
#print axioms Account.run
end MIPStar.Connes.Hinge
