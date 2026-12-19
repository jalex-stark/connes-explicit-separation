import Connes.Phase3Obstruction.Orbit

/-! Sum the rational weighted quadrilaterals and pair odd/even terms. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {d : ℕ}

theorem tightSum (f : ℕ → ℝ) (p : f 0 = 0) (hf : 0 ≤ f 1) (hg : 0 ≤ f 19)
    (q : ∀ (m : ℕ) {r s : ℝ}, 0 < r → 1 ≤ r*s →
      2*f (m+1) ≤ 2*f 1+r*f m+s*f (m+2))
    (w : ∀ m ≤ 19, f (19-m) ≤ 1001/1000*f m+1001*f 19) :
    ∑ i ∈ range 19, f i ≤ 364*f 1+400000*f 19 := by
  let o := f 1 + f 3 + f 5 + f 7 + f 9 + f 11 + f 13 + f 15 + f 17
  let e := f 2 + f 4 + f 6 + f 8 + f 10 + f 12 + f 14 + f 16 + f 18
  have b : 2*o ≤ 18*f 1+1893/1000*e+f 18 := by
    unfold o e
    have a0 := q 2 (r:=1893/1000) (s:=529/1000) (by norm_num) (by norm_num)
    have a1 := q 4 (r:=1364/1000) (s:=734/1000) (by norm_num) (by norm_num)
    have a2 := q 6 (r:=1159/1000) (s:=863/1000) (by norm_num) (by norm_num)
    have a3 := q 8 (r:=1030/1000) (s:=971/1000) (by norm_num) (by norm_num)
    have a4 := q 10 (r:=922/1000) (s:=1085/1000) (by norm_num) (by norm_num)
    have a5 := q 12 (r:=808/1000) (s:=1238/1000) (by norm_num) (by norm_num)
    have a6 := q 14 (r:=655/1000) (s:=1527/1000) (by norm_num) (by norm_num)
    have a7 := q 16 (r:=366/1000) (s:=2893/1000) (by norm_num) (by norm_num)
    norm_num only [Nat.reduceAdd] at a0 a1 a2 a3 a4 a5 a6 a7
    linarith only [a0,a1,a2,a3,a4,a5,a6,a7]
  have u0 := w 1 (by decide)
  have u1 := w 3 (by decide)
  have u2 := w 5 (by decide)
  have u3 := w 7 (by decide)
  have u4 := w 9 (by decide)
  have u5 := w 11 (by decide)
  have u6 := w 13 (by decide)
  have u7 := w 15 (by decide)
  have u8 := w 17 (by decide)
  norm_num only [Nat.reduceSub] at u0 u1 u2 u3 u4 u5 u6 u7 u8
  have h : e ≤ 1001/1000*o+9009*f 19 := by
    unfold e o
    linarith only [u0,u1,u2,u3,u4,u5,u6,u7,u8]
  have z : ∑ i ∈ range 19, f i = o + e := by
    unfold e o
    simp only [sum_range_succ,sum_range_zero,p]
    ring
  linarith only [z,h,b,u0,hf,hg]

theorem orbitSumEq (f : ℕ → ℝ) : (∑ i : F, f i.val) = ∑ j ∈ range 19, f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (ZMod.finEquiv 19).symm _ _ (fun i => rfl)

theorem tightOrbit (x : UnitaryMatrix d) (X : CMatrix d) :
    (∑ i : F, disp (x^i.val) X^2) ≤ 364*disp x X^2 + 400000*disp (x^19) X^2 := by
  let f := fun j : ℕ => disp (x^j) X^2
  have z : f 0 = 0 := by
    have t := disp_pow x 0 X
    rw [Nat.cast_zero,zero_mul] at t
    unfold f
    rw [le_antisymm t (disp_pos _ _)]
    norm_num
  have u : f 1 = disp x X^2 := by simp [f]
  have q (m : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ r*s) :
      2*f (m+1) ≤ 2*f 1+r*f m+s*f (m+2) := by
    rw [u]
    exact orbitLink x X m hr hs
  have h := tightSum f z (sq_nonneg _) (sq_nonneg _) q (orbitMirror x X)
  rw [u,← orbitSumEq] at h
  exact h

#print axioms tightOrbit
end MIPStar.Connes.Phase3Obstruction
