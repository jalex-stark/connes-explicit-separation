import Connes.Dinur.BeamCheck
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation

/-! The 9 exposure inequalities and four upper tails suffice. The
numerical consequence has no list of values at positive counts as input. -/
namespace MIPStar.Connes.Dinur.BeamRun
open CountLaw Finset Real
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

private theorem rounded (c : Cut) (f N j W C : ℕ)
    (jok : j = c.j) (wok : (W:ℝ) = 1000000*c.weight)
    (lo : (C:ℝ) ≤ 1000000*c.weight*c.level N) :
    term N j W C f ≤ 1000000*c.value N f := by
  unfold term Cut.value
  rw [jok,wok]
  linarith only [mul_le_mul_of_nonneg_left lo (avoid_nonneg N c.j f)]

private theorem sumRows (g : Fin 9 → ℝ) : ∑ i, g i =
    g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  simp [Fin.sum_univ_succ]
  ring

def c0 : Cut := ⟨60, 1648932637/2500000000000, 289451137/25000000, 190843/5000000, 914382⟩

private theorem floor0 (f : ℕ) :
    term 5852 60 914382000000 13675839926781 f ≤ 1000000*c0.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c0]) (by norm_num [c0,Cut.level])

private theorem cost0 : c0.bound ≤ 10190290 := by
  have e := sum_le_exp_of_nonneg (x:=190843/5000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c0
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c1 : Cut := ⟨17, 6989072627/10000000000000, 217151989/10000000, 23363/2000000, 258494⟩

private theorem floor1 (f : ℕ) :
    term 5852 17 258494000000 6601848014332 f ≤ 1000000*c1.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c1]) (by norm_num [c1,Cut.level])

private theorem cost1 : c1.bound ≤ 5548059 := by
  have e := sum_le_exp_of_nonneg (x:=23363/2000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c1
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c2 : Cut := ⟨129, 779114883/1250000000000, 191009983/25000000, 761217/10000000, 1987740⟩

private theorem floor2 (f : ℕ) :
    term 5852 129 1987740000000 21121523912568 f ≤ 1000000*c2.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c2]) (by norm_num [c2,Cut.level])

private theorem cost2 : c2.bound ≤ 14073963 := by
  have e := sum_le_exp_of_nonneg (x:=761217/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c2
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c3 : Cut := ⟨7, 7158062583/10000000000000, 3439097353/100000000, 49679/10000000, 109738⟩

private theorem floor3 (f : ℕ) :
    term 5852 7 109738000000 4214379270489 f ≤ 1000000*c3.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c3]) (by norm_num [c3,Cut.level])

private theorem cost3 : c3.bound ≤ 3755295 := by
  have e := sum_le_exp_of_nonneg (x:=49679/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c3
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c4 : Cut := ⟨493, 5220825527/10000000000000, 360075687/100000000, 2334413/10000000, 27884744⟩

private theorem floor4 (f : ℕ) :
    term 5852 493 27884744000000 154984296820405 f ≤ 1000000*c4.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c4]) (by norm_num [c4,Cut.level])

private theorem cost4 : c4.bound ≤ 79502026 := by
  have e := sum_le_exp_of_nonneg (x:=2334413/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c4
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c5 : Cut := ⟨2462, 2860921343/10000000000000, 54123787/50000000, 6315403/10000000, 37443908⟩

private theorem floor5 (f : ℕ) :
    term 5852 2462 37443908000000 51249515135841 f ≤ 1000000*c5.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c5]) (by norm_num [c5,Cut.level])

private theorem cost5 : c5.bound ≤ 21553859 := by
  have e := sum_le_exp_of_nonneg (x:=6315403/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c5
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c6 : Cut := ⟨2345, 122536231/400000000000, 119385923/100000000, 6210999/10000000, 432775250⟩

private theorem floor6 (f : ℕ) :
    term 5852 2345 432775250000000 660713554209096 f ≤ 1000000*c6.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c6]) (by norm_num [c6,Cut.level])

private theorem cost6 : c6.bound ≤ 277635768 := by
  have e := sum_le_exp_of_nonneg (x:=6210999/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c6
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c7 : Cut := ⟨41, 6755683921/10000000000000, 1439548027/100000000, 13419/500000, 230796⟩

private theorem floor7 (f : ℕ) :
    term 5852 41 230796000000 4139294478699 f ≤ 1000000*c7.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c7]) (by norm_num [c7,Cut.level])

private theorem cost7 : c7.bound ≤ 3234439 := by
  have e := sum_le_exp_of_nonneg (x:=13419/500000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c7
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c8 : Cut := ⟨1, 733555013/1000000000000, 8311795983/100000000, 1469/2000000, 53745⟩

private theorem floor8 (f : ℕ) :
    term 5852 1 53745000000 4694568784038 f ≤ 1000000*c8.value 5852 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c8]) (by norm_num [c8,Cut.level])

private theorem cost8 : c8.bound ≤ 4463895 := by
  have e := sum_le_exp_of_nonneg (x:=1469/2000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c8
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def cuts : Fin 9 → Cut := ![c0,c1,c2,c3,c4,c5,c6,c7,c8]

private theorem split (f : ℕ) :
    score 5852 cuts f = c0.value 5852 f + c1.value 5852 f + c2.value 5852 f + c3.value 5852 f + c4.value 5852 f + c5.value 5852 f + c6.value 5852 f + c7.value 5852 f + c8.value 5852 f := by
  rw [score,sumRows]
  rfl

theorem lowerZero : (921394820:ℝ) ≤ score 5852 cuts 0 := by
  rw [split]
  simp only [Cut.value,Cut.level,c0,c1,c2,c3,c4,c5,c6,c7,c8]
  rw [avoid_zero (by decide : 60 ≤ 5852),avoid_zero (by decide : 17 ≤ 5852),avoid_zero (by decide : 129 ≤ 5852),avoid_zero (by decide : 7 ≤ 5852),avoid_zero (by decide : 493 ≤ 5852),avoid_zero (by decide : 2462 ≤ 5852),avoid_zero (by decide : 2345 ≤ 5852),avoid_zero (by decide : 41 ≤ 5852),avoid_zero (by decide : 1 ≤ 5852)]
  norm_num

theorem cost : (∑ i, (cuts i).bound) ≤ (419957594:ℝ) := by
  rw [sumRows]
  change c0.bound + c1.bound + c2.bound + c3.bound + c4.bound + c5.bound + c6.bound + c7.bound + c8.bound ≤ _
  exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add cost0 cost1) cost2) cost3) cost4) cost5) cost6) cost7) cost8) (by norm_num)

theorem lowerPos (f : ℕ) (hf : 0 < f) (hn : f ≤ 5852) :
    -(80064683:ℝ) ≤ score 5852 cuts f := by
  rw [split]
  have h := certificate f hf hn
  unfold total at h
  linarith only [h,floor0 f,floor1 f,floor2 f,floor3 f,floor4 f,floor5 f,floor6 f,floor7 f,floor8 f]

theorem count_bound {p : ℕ → ℝ} (hp : ∀ f ≤ 5852, 0 ≤ p f)
    (mass : ∑ f ∈ range 5853, p f = 1)
    (exposure : ∀ i, (cuts i).Valid 5852 p) :
    p 0 ≤ (500022277:ℝ)/1001459503 := by
  have h := dual hp mass exposure lowerZero lowerPos cost (by norm_num)
  rw [all_tests] at h
  linarith only [h]

theorem capped {p : ℕ → ℝ} {s : ℝ} (hp : ∀ f ≤ 5852, 0 ≤ p f)
    (mass : ∑ f ∈ range 5853, p f = 1)
    (exposure : ∀ i, (cuts i).Valid 5852 p)
    (loss : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499961 := by
  have e := sum_le_exp_of_nonneg (x:=87/100) (by norm_num) 10
  norm_num [sum_range_succ,Nat.factorial] at e
  have b : 2.38691 ≤ exp (87/100) := by linarith only [e]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.38691) b 10
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(87/100)=87/10 by norm_num] at g
  have tail : exp (-(87/10)) ≤ 1/2.38691^10 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    exact g
  linarith only [loss,tail,count_bound hp mass exposure]

theorem bits :
    2*(3862702+1823702) = (11372808:ℕ) ∧
    2*((3862702+7)/8 + (1823702+7)/8) = (1421602:ℕ) := by decide +kernel


theorem question : 5852*635826251 + 141845779148 = (3862701*10^6:ℕ) ∧
    87*(3*5852*167919638233+141845779148*1911)*10^6 ≤ (15*141845779148^2:ℕ) := by decide +kernel
#print axioms question

theorem answer : 5852*298223989 + 78495216372 = (1823702*10^6:ℕ) ∧
    87*(3*5852*50351874501+78495216372*1188)*10^6 ≤ (15*78495216372^2:ℕ) := by decide +kernel
#print axioms answer

/-- The paper proof needs the exposure inequalities only at uncapped
success at least 49 percent. The four upper tails enter as one premise. -/
theorem conditional {p : ℕ → ℝ} {s : ℝ} (hp : ∀ f ≤ 5852, 0 ≤ p f)
    (mass : ∑ f ∈ range 5853, p f = 1)
    (exposure : 0.49 ≤ p 0 → ∀ i, (cuts i).Valid 5852 p)
    (loss : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499961 := by
  by_cases h : 0.49 ≤ p 0
  · exact capped hp mass (exposure h) loss
  have e := sum_le_exp_of_nonneg (x:=87/10) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  have tail : exp (-(87/10)) ≤ 1/1000 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith only [e]
  linarith only [h,loss,tail]
#print axioms conditional

#print axioms lowerZero
#print axioms cost
#print axioms lowerPos
#print axioms count_bound
#print axioms capped
#print axioms bits
end
end MIPStar.Connes.Dinur.BeamRun
