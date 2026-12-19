import Connes.Phase3Obstruction.Oriented

/-! Average the potential over the central digit. For the squared term,
bound both digits relative to 9 and use their equal second moments.
The last two scalar means are evaluated as degree-four polynomials. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Skew (account)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def signDiff (n j k : F) :=
  (if n.val ≤ 9 then (1:ℝ) else -1)*(account j k-account j (k-n*j))
def slope (j : F) := 11/19*(2*(j.val:ℝ)-19)
def oneX (j k n : F) := 2*(rate j*arc n + 37 + signDiff n j k)
def oneY (_ _ n : F) := 2*(19*arc n + 37)
def all (f : F → F → F → ℝ) := avg fun j => avg fun k => avg fun n => (f j k n)^2

theorem centered (n j : F) : avg (signDiff n j) = 0 := by
  have h : avg (fun k => account j (k-n*j)) = avg (account j) := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      avg_equiv (Equiv.addRight (-(n*j))) (account j)
  unfold signDiff
  rw [avg_mul,avg_sub,h,sub_self,mul_zero]

theorem delta2 (n j : F) : avg (fun k => signDiff n j k ^ 2) ≤ 120 * slope j ^ 2 := by
  let f (k : F) := ((k.val:ℝ)-9)^2
  have h : avg f = 30 := by
    have a : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
    have b : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
    have e (i : F) : f i = (i.val:ℝ)^2 - 18*i.val + 81 := by unfold f; ring
    simp only [Crown.Grid.avg_eq,e,sum_add_distrib,sum_sub_distrib,← mul_sum,a,b,
      sum_const,card_univ,show Fintype.card F=19 by decide,nsmul_eq_mul]
    norm_num
  have b : avg (fun k => f (k-n*j)) = avg f := by
    apply Eq.trans _ (avg_equiv (Equiv.addRight (-(n*j))) f)
    exact avg_congr (fun k => congrArg f (sub_eq_add_neg k (n*j)))
  have m (k : F) : signDiff n j k ^ 2 ≤ 2*slope j^2 * (f k + f (k-n*j)) := by
    have t : signDiff n j k ^ 2 = slope j^2 * ((k.val:ℝ)-(k-n*j).val)^2 := by
      unfold signDiff account slope
      split <;> ring
    rw [t,mul_comm 2 (slope j^2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold f
    linarith only [sq_nonneg ((k.val:ℝ)+(k-n*j).val-18)]
  apply (avg_mono m).trans_eq
  rw [avg_mul,avg_add,b,h]
  ring

theorem oneMean (j n : F) :
    avg (fun k => oneX j k n ^ 2) ≤ 4*((rate j*arc n+37)^2 + 120*slope j^2) := by
  have e (k : F) : oneX j k n^2 = 4*((rate j*arc n+37)^2 +
      2*(rate j*arc n+37)*signDiff n j k + signDiff n j k^2) := by unfold oneX; ring
  simp only [e,avg_mul,avg_add,avg_const,centered]
  linarith only [delta2 n j]

theorem arcSq (a b : ℝ) :
    avg (fun n => (a*arc n+b)^2) = 30*a^2 + 2*a*b*(90/19) + b^2 := by
  have u : ∑ i, arc i = 90 := by unfold arc; norm_cast
  have v : ∑ i, arc i ^ 2 = 570 := by unfold arc; norm_cast
  have e (i : F) : (a*arc i+b)^2 = a^2*arc i^2 + 2*a*b*arc i + b^2 := by ring
  simp only [Crown.Grid.avg_eq,e,sum_add_distrib,← mul_sum,u,v,sum_const,card_univ,
    show Fintype.card F=19 by decide,nsmul_eq_mul]
  push_cast
  ring

def polynomial (j : F) :=
  4*((30*rate j^2 + 2*rate j*37*(90/19) + 37^2) + 120*slope j^2)

theorem exactMean : avg polynomial ≤ 601000 := by
  have a : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
  have b : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
  have c : ∑ i : F, (i.val:ℝ)^3 = 29241 := by norm_cast
  have d : ∑ i : F, (i.val:ℝ)^4 = 432345 := by norm_cast
  have e (i : F) : polynomial i =
    (507/10)* (i.val:ℝ)^4 + (-9633/5)* (i.val:ℝ)^3 + (105052641/7220)* (i.val:ℝ)^2 + (27092853/380)* (i.val:ℝ)^1 + 470443633/3040 := by
    unfold polynomial rate slope
    ring
  simp only [Crown.Grid.avg_eq,e,pow_one,sum_add_distrib,←mul_sum,a,b,c,d,
    sum_const,card_univ,show Fintype.card F=19 by decide,nsmul_eq_mul]
  norm_num

theorem costs : all oneX ≤ 601000 ∧ all oneY ≤ 76000 := by
  constructor
  · apply le_trans _ exactMean
    apply avg_mono
    intro j
    rw [avg_comm (fun k n => oneX j k n ^ 2)]
    apply (avg_mono (oneMean j)).trans_eq
    rw [avg_mul,avg_add,arcSq,avg_const]
    rfl
  · apply avg_le
    intro j
    apply avg_le
    intro k
    unfold oneY
    simp only [mul_pow,avg_mul,arcSq]
    norm_num

#print axioms costs
end
end MIPStar.Connes.Phase3Obstruction.Oriented
