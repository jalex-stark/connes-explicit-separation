import Connes.Dinur.LumenCheck
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation

/-! The 10 exposure inequalities and four upper tails suffice. The
numerical consequence has no list of values at positive counts as input. -/
namespace MIPStar.Connes.Dinur.LumenRun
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

private theorem sumRows (g : Fin 10 → ℝ) : ∑ i, g i =
    g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  simp [Fin.sum_univ_succ]
  ring

def c0 : Cut := ⟨1, 426587921/625000000000, 9038344971/100000000, 171/250000, 50624⟩

private theorem floor0 (f : ℕ) :
    term 6278 1 50624000000 4789330865518 f ≤ 1000000*c0.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c0]) (by norm_num [c0,Cut.level])

private theorem cost0 : c0.bound ≤ 4572444 := by
  have e := sum_le_exp_of_nonneg (x:=171/250000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c0
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c1 : Cut := ⟨13, 6561251623/10000000000000, 2680016833/100000000, 42033/5000000, 199094⟩

private theorem floor1 (f : ℕ) :
    term 6278 13 199094000000 6109297777621 f ≤ 1000000*c1.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c1]) (by norm_num [c1,Cut.level])

private theorem cost1 : c1.bound ≤ 5291086 := by
  have e := sum_le_exp_of_nonneg (x:=42033/5000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c1
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c2 : Cut := ⟨9, 66294963/100000000000, 3299338547/100000000, 58973/10000000, 40580⟩

private theorem floor2 (f : ℕ) :
    term 6278 9 40580000000 1499627602322 f ≤ 1000000*c2.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c2]) (by norm_num [c2,Cut.level])

private theorem cost2 : c2.bound ≤ 1331000 := by
  have e := sum_le_exp_of_nonneg (x:=58973/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c2
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c3 : Cut := ⟨126, 5786107357/10000000000000, 764509459/100000000, 697139/10000000, 2194806⟩

private theorem floor3 (f : ℕ) :
    term 6278 126 2194806000000 23422395638189 f ≤ 1000000*c3.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c3]) (by norm_num [c3,Cut.level])

private theorem cost3 : c3.bound ≤ 15649579 := by
  have e := sum_le_exp_of_nonneg (x:=697139/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c3
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c4 : Cut := ⟨64, 1529585397/2500000000000, 289666723/25000000, 377741/10000000, 360263⟩

private theorem floor4 (f : ℕ) :
    term 6278 64 360263000000 5386267035932 f ≤ 1000000*c4.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c4]) (by norm_num [c4,Cut.level])

private theorem cost4 : c4.bound ≤ 4019511 := by
  have e := sum_le_exp_of_nonneg (x:=377741/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c4
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c5 : Cut := ⟨530, 303501609/625000000000, 360285377/100000000, 466157/2000000, 27947335⟩

private theorem floor5 (f : ℕ) :
    term 6278 530 27947335000000 155229269403681 f ≤ 1000000*c5.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c5]) (by norm_num [c5,Cut.level])

private theorem cost5 : c5.bound ≤ 79755811 := by
  have e := sum_le_exp_of_nonneg (x:=466157/2000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c5
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c6 : Cut := ⟨2645, 667748103/2500000000000, 27080621/25000000, 1263237/2000000, 43202714⟩

private theorem floor6 (f : ℕ) :
    term 6278 2645 43202714000000 59162294880910 f ≤ 1000000*c6.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c6]) (by norm_num [c6,Cut.level])

private theorem cost6 : c6.bound ≤ 24884068 := by
  have e := sum_le_exp_of_nonneg (x:=1263237/2000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c6
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c7 : Cut := ⟨2519, 357417953/1250000000000, 119469707/100000000, 6210797/10000000, 426964580⟩

private theorem floor7 (f : ℕ) :
    term 6278 2519 426964580000000 652197891828040 f ≤ 1000000*c7.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c7]) (by norm_num [c7,Cut.level])

private theorem cost7 : c7.bound ≤ 274105847 := by
  have e := sum_le_exp_of_nonneg (x:=6210797/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c7
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c8 : Cut := ⟨44, 3132403173/5000000000000, 1440624571/100000000, 267077/10000000, 619139⟩

private theorem floor8 (f : ℕ) :
    term 6278 44 619139000000 11099285224775 f ≤ 1000000*c8.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c8]) (by norm_num [c8,Cut.level])

private theorem cost8 : c8.bound ≤ 8684404 := by
  have e := sum_le_exp_of_nonneg (x:=267077/10000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c8
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c9 : Cut := ⟨6, 1337512887/2000000000000, 4087371657/100000000, 7959/2000000, 36012⟩

private theorem floor9 (f : ℕ) :
    term 6278 6 36012000000 1617136867027 f ≤ 1000000*c9.value 6278 f :=
  rounded _ _ _ _ _ _ rfl (by norm_num [c9]) (by norm_num [c9,Cut.level])

private theorem cost9 : c9.bound ≤ 1466099 := by
  have e := sum_le_exp_of_nonneg (x:=7959/2000000) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Cut.bound c9
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def cuts : Fin 10 → Cut := ![c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]

private theorem split (f : ℕ) :
    score 6278 cuts f = c0.value 6278 f + c1.value 6278 f + c2.value 6278 f + c3.value 6278 f + c4.value 6278 f + c5.value 6278 f + c6.value 6278 f + c7.value 6278 f + c8.value 6278 f + c9.value 6278 f := by
  rw [score,sumRows]
  rfl

theorem lowerZero : (920512797:ℝ) ≤ score 6278 cuts 0 := by
  rw [split]
  simp only [Cut.value,Cut.level,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
  rw [avoid_zero (by decide : 1 ≤ 6278),avoid_zero (by decide : 13 ≤ 6278),avoid_zero (by decide : 9 ≤ 6278),avoid_zero (by decide : 126 ≤ 6278),avoid_zero (by decide : 64 ≤ 6278),avoid_zero (by decide : 530 ≤ 6278),avoid_zero (by decide : 2645 ≤ 6278),avoid_zero (by decide : 2519 ≤ 6278),avoid_zero (by decide : 44 ≤ 6278),avoid_zero (by decide : 6 ≤ 6278)]
  norm_num

theorem cost : (∑ i, (cuts i).bound) ≤ (419759849:ℝ) := by
  rw [sumRows]
  change c0.bound + c1.bound + c2.bound + c3.bound + c4.bound + c5.bound + c6.bound + c7.bound + c8.bound + c9.bound ≤ _
  exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add cost0 cost1) cost2) cost3) cost4) cost5) cost6) cost7) cost8) cost9) (by norm_num)

theorem lowerPos (f : ℕ) (hf : 0 < f) (hn : f ≤ 6278) :
    -(79542536:ℝ) ≤ score 6278 cuts f := by
  rw [split]
  have h := certificate f hf hn
  unfold total at h
  linarith only [h,floor0 f,floor1 f,floor2 f,floor3 f,floor4 f,floor5 f,floor6 f,floor7 f,floor8 f,floor9 f]

theorem count_bound {p : ℕ → ℝ} (hp : ∀ f ≤ 6278, 0 ≤ p f)
    (mass : ∑ f ∈ range 6279, p f = 1)
    (exposure : ∀ i, (cuts i).Valid 6278 p) :
    p 0 ≤ (499302385:ℝ)/1000055333 := by
  have h := dual hp mass exposure lowerZero lowerPos cost (by norm_num)
  rw [all_tests] at h
  linarith only [h]

theorem capped {p : ℕ → ℝ} {s : ℝ} (hp : ∀ f ≤ 6278, 0 ≤ p f)
    (mass : ∑ f ∈ range 6279, p f = 1)
    (exposure : ∀ i, (cuts i).Valid 6278 p)
    (loss : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499942 := by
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
    2*(4843539+1890161) = (13467400:ℕ) ∧
    2*((4843539+7)/8 + (1890161+7)/8) = (1683428:ℕ) := by decide +kernel


theorem question : 6278*746908204 + 154448295288 = (4843538*10^6:ℕ) ∧
    87*(3*6278*185390470605+154448295288*2093)*10^6 ≤ (15*154448295288^2:ℕ) := by decide +kernel
#print axioms question

theorem answer : 6278*288438804 + 79342188488 = (1890161*10^6:ℕ) ∧
    87*(3*6278*48051570872+79342188488*1188)*10^6 ≤ (15*79342188488^2:ℕ) := by decide +kernel
#print axioms answer

/-- The paper proof needs the exposure inequalities only at uncapped
success at least 49 percent. The four upper tails enter as one premise. -/
theorem conditional {p : ℕ → ℝ} {s : ℝ} (hp : ∀ f ≤ 6278, 0 ≤ p f)
    (mass : ∑ f ∈ range 6279, p f = 1)
    (exposure : 0.49 ≤ p 0 → ∀ i, (cuts i).Valid 6278 p)
    (loss : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499942 := by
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
end MIPStar.Connes.Dinur.LumenRun
