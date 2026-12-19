import Connes.Phase3Obstruction.CompassTransfer

/-! The centered central digit has variance 30. Its translates
have equal mean and variance, so a sum of n of them has second
moment at most 30 n². No independence is assumed. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Crown Crown.Grid AltPort FiveSharp Finset Hinge
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem centerMoments : avg center = 0 ∧ avg (fun k => center k^2) = 30 := by
  have h : center = (fun k : F => (0:ℝ)*(k.val:ℝ)^2+1*k.val+(-9)) := by
    funext k
    unfold center
    ring
  rw [h]
  obtain ⟨u,v⟩ := Atlas.moments 0 1 (-9)
  rw [u,v]
  norm_num [Atlas.first,Atlas.second]

theorem translated (i : F) (f : F → ℝ) : avg (fun k => f (k-i)) = avg f := by
  apply Eq.trans _ (avg_equiv (Equiv.addRight (-i)) f)
  exact avg_congr (fun k => congrArg f (sub_eq_add_neg k i))

theorem walkMean (n : ℕ) (j : F) : avg (weight n j) = 0 := by
  induction n with
  | zero => change avg (fun k => weight 0 j k) = 0; simp only [weight,range_zero,sum_empty,avg_const]
  | succ n ih =>
    have p : weight (n+1) j = fun k => weight n j k+center (k-((n:F)+1)*j) := by
      funext k
      exact sum_range_succ _ _
    rw [p,avg_add,ih,translated,centerMoments.1,add_zero]

theorem walkSquare (n : ℕ) (j : F) : avg (fun k => weight n j k^2) ≤ 30*(n:ℝ)^2 := by
  let g (n : ℕ) (k : F) := ∑ i ∈ range n, center (k-((i:F)+1)*j)^2
  have u (n : ℕ) : avg (g n) = 30*n := by
    induction n with
    | zero => simp only [g,range_zero,sum_empty,avg_const,Nat.cast_zero,mul_zero]
    | succ n ih =>
      have p : g (n+1) = fun k => g n k+center (k-((n:F)+1)*j)^2 := by
        funext k
        exact sum_range_succ _ _
      rw [p,avg_add,ih,translated _ (fun k => center k^2),centerMoments.2,Nat.cast_succ]
      ring
  have t (k : F) : weight n j k^2 ≤ n*g n k := by
    simpa only [card_range] using (sq_sum_le_card_mul_sum_sq
      (s:=range n) (f:=fun i => center (k-((i:F)+1)*j)))
  apply (avg_mono t).trans_eq
  rw [avg_mul,u]
  ring

theorem advanceMoments (n j : F) :
    avg (advance n j) = 0 ∧ avg (fun k => advance n j k^2) ≤ 30*arc n^2 := by
  by_cases hn : n.val ≤ 9
  · have p : advance n j = weight n.val j := by funext k;exact if_pos hn
    rw [p,arc,min_eq_left (by omega)]
    exact ⟨walkMean _ _,walkSquare _ _⟩
  have p : advance n j = fun k => weight (-n).val j (k-n*j) := by funext k;exact if_neg hn
  have neg : (-n).val = 19-n.val := by
    rw [ZMod.neg_val,if_neg (by intro h; subst n; norm_num at hn)]
  rw [p,arc,min_eq_right (by omega),←neg,translated,translated _ (fun k => weight (-n).val j k^2)]
  exact ⟨walkMean _ _,walkSquare _ _⟩

#print axioms advanceMoments
end
end MIPStar.Connes.Phase3Obstruction.Compass
