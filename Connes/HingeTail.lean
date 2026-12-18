module

public import Connes.HingeRun

@[expose] public section
/-! HINGE §5. Six precision doublings followed by three scalar
estimates. The last three belong to the same nine-block run. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted
variable {d n i k m : ℕ} [NeZero d] {B : Base d} {Z : CMatrix d} {q a : ℝ}

namespace Run
theorem step (h : Run B n k q Z) (hi : i < k) {w v : ℝ} (hv : 0 ≤ v)
    (he : Real.sqrt (cost B.G ((Weighted.block B n ^ i) Z)) ≤ w*q)
    (ht : 5780000*w + 2^29 ≤ v^2) :
    Real.sqrt (cost B.G ((Weighted.block B n ^ (i+1)) Z)) ≤ v*q := by
  have f := h i hi
  rw [pow_succ',Module.End.mul_apply]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hv f.pos,f.gain.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right he f.pos,mul_le_mul_of_nonneg_right ht (sq_nonneg q)]

theorem tail (h : Run B n 9 (budget (m+46) a) Z) (ha : 0 ≤ a)
    (ht : Real.sqrt (cost B.G Z) ≤ budget i a)
    (hu : i ≤ m+9) (hm : m+21 < i+2^6) :
    Real.sqrt (cost B.G ((Weighted.block B n ^ 9) Z)) ≤ 7/4*budget (m+24) a ∧
      hsNorm (Z - (Weighted.block B n ^ 9) Z) ≤ 284*budget i a := by
  have f : Run B n 6 (budget (m+46) a) Z := fun j hj => h j (by omega)
  have w : Cascade.Follows B.G (budget (m+21+32) a)
      (fun j => (Weighted.block B n ^ j) Z) 6 := f.track
  have y : Real.sqrt (cost B.G ((Weighted.block B n ^ 0) Z)) ≤ budget i a := by
    rwa [pow_zero,Module.End.one_apply]
  have u := w.fast ha y (by omega) hm
  have v : budget (m+21) a = 2^25 * budget (m+46) a := by
    rw [budget,budget,← mul_assoc,tiny_shift]
  rw [v] at u
  have l := h.step (i:=6) (v:=14000000) (by decide) (by norm_num) u (by norm_num)
  have s := h.step (i:=7) (v:=9000000) (by decide) (by norm_num) l (by norm_num)
  constructor
  · have t := h.step (i:=8) (v:=7/4*2^22) (by decide) (by norm_num) s (by norm_num)
    have e : budget (m+24) a = 2^22 * budget (m+46) a := by
      rw [budget,budget,← mul_assoc,tiny_shift]
    rw [e,← mul_assoc]
    exact t
  · have t := h.travel
    rw [Nat.cast_ofNat] at t
    have z := budget_shift (n:=m+46) (m:=37) (k:=i) ha (by omega)
    linarith only [t,ht,z,budget_nonneg (m+46) ha,
      Real.sqrt_nonneg (cost B.G ((Weighted.block B n ^ 9) Z))]

#print axioms tail
end Run

theorem cut_bound (a : ℝ) {j : ℕ} (hj : 2*j ≤ i+m+10) :
    32 * (7/4*budget (m+24) a) * (284*budget i a) ≤ (budget j a)^2 := by
  have h := budget_shift (n:=(m+24)+i) (m:=14) (k:=j*2) (sq_nonneg a) (by omega)
  have k := budget_nonneg (m+24+i) (sq_nonneg a)
  rw [sq a,← budget_mul] at h k
  rw [budget_sq,sq a]
  linarith only [h,k]

#print axioms cut_bound
end MIPStar.Connes.Hinge
