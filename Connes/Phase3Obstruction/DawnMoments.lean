import Connes.Phase3Obstruction.DawnLamp

/-! Average the moving central digit over j and k jointly. Distinct
positions of a short walk give independent linear coordinates, so
the centered sum has variance 30 times its length. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Crown Crown.Grid AltPort Finset Hinge
open Compass (weight center advance centerMoments translated)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

theorem orthogonal (r s : F) (h : r ≠ s) :
    avg (fun j => avg (fun k => center (k-r*j)*center (k-s*j))) = 0 := by
  have p (j : F) : avg (fun k => center (k-r*j)*center (k-s*j)) =
      avg (fun k => center k*center (k+(r-s)*j)) := by
    apply Eq.trans _ (Compass.translated (r*j) (fun k => center k*center (k+(r-s)*j)))
    apply avg_congr
    intro k
    rw [show k-r*j+(r-s)*j=k-s*j by ring]
  simp only [p]
  rw [avg_comm]
  simp only [avg_mul,affine center (r-s) _ (sub_ne_zero.mpr h),centerMoments.1,mul_zero,avg_const]

theorem commute (n : ℕ) (f : ℕ → F → ℝ) :
    avg (fun j => ∑ i ∈ range n, f i j) = ∑ i ∈ range n, avg (f i) := by
  induction n with
  | zero => simp only [range_zero,sum_empty,avg_const]
  | succ n ih => simp only [sum_range_succ,avg_add,ih]

theorem walkSquare (n : ℕ) (hn : n ≤ 19) :
    avg (fun j => avg (fun k => weight n j k ^ 2)) = 30*n := by
  induction n with
  | zero => simp only [Compass.weight,range_zero,sum_empty,zero_pow (by decide : (2:ℕ)≠0),
      avg_const,Nat.cast_zero,mul_zero]
  | succ n ih =>
    let h (j k : F) := center (k-((n:F)+1)*j)
    have p (j k : F) : weight (n+1) j k^2 =
        weight n j k^2 + 2*(weight n j k*h j k) + h j k^2 := by
      rw [show weight (n+1) j k = weight n j k + h j k from sum_range_succ _ _,add_sq,mul_assoc]
    have u : avg (fun j => avg (fun k => weight n j k*h j k)) = 0 := by
      have w (i : ℕ) (hi : i ∈ range n) : (i:F)+1 ≠ n+1 := by
        rw [ne_eq,add_left_inj]
        intro e
        have l := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt (show i<19 by have := mem_range.mp hi;omega),
          ZMod.val_natCast_of_lt (show n<19 by omega)] at l
        exact (Nat.ne_of_lt (mem_range.mp hi)) l
      unfold Compass.weight h
      simp only [sum_mul]
      rw [show (fun j : F => avg (fun k => ∑ i ∈ range n, center (k-((i:F)+1)*j)*center (k-((n:F)+1)*j))) =
          (fun j : F => ∑ i ∈ range n, avg fun k => center (k-((i:F)+1)*j)*center (k-((n:F)+1)*j)) from
        funext (fun j => commute n (fun i k => center (k-((i:F)+1)*j)*center (k-((n:F)+1)*j))),
        commute n (fun i j => avg fun k => center (k-((i:F)+1)*j)*center (k-((n:F)+1)*j))]
      exact sum_eq_zero fun i hi => orthogonal _ _ (w i hi)
    have v (j : F) : avg (fun k => h j k^2) = 30 :=
      (Compass.translated _ (fun k => center k^2)).trans centerMoments.2
    simp only [p,avg_add,avg_mul,u,ih (by omega),v,avg_const,Nat.cast_succ]
    ring

theorem square (n : F) :
    avg (fun j => avg (fun k => advance n j k^2)) = 30*arc n := by
  by_cases hn : n.val ≤ 9
  · rw [arc,min_eq_left (by omega)]
    simp only [Compass.advance,if_pos hn]
    exact walkSquare _ (by omega)
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro h;subst n;norm_num at hn)]
  have e (j : F) : avg (fun k => advance n j k^2) = avg (fun k => weight (-n).val j k^2) := by
    simp only [Compass.advance,if_neg hn]
    exact Compass.translated _ (fun k => weight (-n).val j k^2)
  rw [arc,min_eq_right (by omega),←neg]
  simp only [e]
  exact walkSquare _ (by omega)

#print axioms square
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
