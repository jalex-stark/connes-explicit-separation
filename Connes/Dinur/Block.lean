import Connes.Dinur.Doubling
import Mathlib.Tactic.Positivity

/-! Independent integer and scalar check of the 256-block calculation.
With gap ε>0, n=256*h, Kᵢ=−log pᵢ, put Xᵢ=M Kᵢ/(h ε) and
dᵢ=M sqrt(rᵢ/ε). The two hypotheses in 'StepBounds' are the
log-increment bound and the unsquared matching exposure bound.
No operator-theoretic hypotheses are silently discharged here. -/
namespace MIPStar.Connes.Dinur.Block
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000
def M : ℕ := 1000000
theorem Mpos : 0 < M := by decide
def inc (v : ℕ) := (M-v)^2/M

def check : ℕ → ℕ → List ℕ → Bool
  | 0,x,_ => Nat.ble 35868365 x
  | _+1,_,[] => false
  | t+1,x,v::vs =>
    Nat.ble (2*M*(x+M)) ((t+1)*v^2) && check t (x+inc v) vs

def StepBounds (h : ℕ) (X d : ℕ → ℝ) : Prop :=
  ∀ i, i < 256*h →
    d i ^ 2 ≤ (M:ℝ)*h*(X (i+1)-X i) ∧
    (max 0 ((M:ℝ)-d i))^2*((256*h:ℕ)- (i:ℝ)) ≤ 2*(M:ℝ)*h*X i

theorem single {h x t v i : ℕ} {X d : ℕ → ℝ} (H : StepBounds h X d)
    (hpos : 0 < h) (tpos : 0 < t) (tfit : i + t*h ≤ 256*h)
    (vok : 2*M*(x+M) ≤ t*v^2) (small : X i ≤ x+(M:ℝ)) :
    (inc v:ℝ) ≤ h*(X (i+1)-X i) := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast tpos
  have hh : 0 < (h:ℝ) := by exact_mod_cast hpos
  have mm : 0 < (M:ℝ) := by exact_mod_cast Mpos
  have nlt : i < 256*h := by
    have := Nat.mul_pos tpos hpos
    omega
  obtain ⟨hd,hs⟩ := H i nlt
  have bound : (t:ℝ)*h ≤ ↑(256*h:ℕ) - (i:ℝ) := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast tfit
  have val : 2*(M:ℝ)*(x+M) ≤ t*(v:ℝ)^2 := by exact_mod_cast vok
  let a := max 0 ((M:ℝ)-d i)
  have atv : a^2 ≤ (v:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos ht hh)
    calc
      _ ≤ a^2*(↑(256*h:ℕ)-(i:ℝ)) := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
      _ ≤ 2*(M:ℝ)*h*X i := hs
      _ ≤ 2*(M:ℝ)*h*(x+(M:ℝ)) := mul_le_mul_of_nonneg_left small (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right val hh.le]
  have le : a ≤ (v:ℝ) := by nlinarith only [atv,show 0 ≤ (v:ℝ) by positivity]
  have use : (↑(M-v:ℕ):ℝ)^2 ≤ d i^2 := by
    by_cases hv : v ≤ M
    · rw [Nat.cast_sub hv]
      have aa : (M:ℝ) - d i ≤ v := (le_max_right _ _).trans le
      have hm : (v:ℝ) ≤ M := by exact_mod_cast hv
      nlinarith only [aa,hm]
    · rw [Nat.sub_eq_zero_of_le (by omega : M ≤ v),Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  have low : (M:ℝ)*↑(inc v) ≤ (↑(M-v:ℕ):ℝ)^2 := by
    exact_mod_cast Nat.mul_div_le ((M-v)^2) M
  apply le_of_mul_le_mul_left _ mm
  linarith only [low,use,hd]

theorem jump {h x t v i : ℕ} {X d : ℕ → ℝ} (H : StepBounds h X d) (mono : Monotone X)
    (hpos : 0 < h) (tpos : 0 < t) (tfit : (i+h) + t*h ≤ 256*h)
    (vok : 2*M*(x+M) ≤ t*v^2) (start : (x:ℝ) ≤ X i) :
    (↑(x+inc v:ℕ):ℝ) ≤ X (i+h) := by
  have hh : 0 < (h:ℝ) := by exact_mod_cast hpos
  by_cases small : X (i+h) ≤ x+(M:ℝ)
  · have go (k : ℕ) (fit : k ≤ h) :
        k*(inc v:ℝ) ≤ h*(X (i+k)-X i) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have l : i+k ≤ i+h := by omega
        have step := single H hpos tpos (i:=i+k) (by omega) vok ((mono l).trans small)
        rw [Nat.cast_succ, ← Nat.add_assoc]
        linarith only [ih (by omega),step]
    have g := le_of_mul_le_mul_left (go h le_rfl) hh
    rw [Nat.cast_add]
    linarith only [start,g]
  · have g : inc v ≤ M := by
      unfold inc
      exact (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.sub_le M v) 2)).trans
        (by rw [sq,Nat.mul_div_cancel _ Mpos])
    exact le_trans (by exact_mod_cast Nat.add_le_add_left g x : (↑(x+inc v:ℕ):ℝ) ≤ x+(M:ℝ))
      (not_le.mp small).le

theorem run {h : ℕ} {X d : ℕ → ℝ} (H : StepBounds h X d) (mono : Monotone X)
    (hpos : 0 < h) {i x t : ℕ} {vl : List ℕ}
    (fits : i+(t+1)*h ≤ 256*h) (start : (x:ℝ) ≤ X i)
    (certificate : check t x vl = true) : 35868365 ≤ X (256*h) := by
  induction t generalizing x i vl with
  | zero =>
    rw [check] at certificate
    have hx : 35868365 ≤ x := Nat.ble_eq.mp certificate
    exact le_trans (by exact_mod_cast hx : (35868365:ℝ) ≤ x)
      (start.trans (mono (by omega)))
  | succ t ih =>
    cases vl with
    | nil => simp [check] at certificate
    | cons v vs =>
      rw [check,Bool.and_eq_true] at certificate
      have fit : i+h+(t+1)*h ≤ 256*h := by
        rw [Nat.succ_mul] at fits
        omega
      exact ih fit (jump H mono hpos (Nat.succ_pos _) fit (Nat.ble_eq.mp certificate.1) start)
        certificate.2

def roots : List ℕ := [
    88562,120063,143503,162779,179409,194174,207534,219793,231156,241778,
    251770,261222,270203,278771,286971,294843,302419,309726,316790,323631,
    330267,336714,342986,349095,355054,360872,366558,372120,377567,382905,
    388140,393279,398325,403285,408163,412964,417690,422346,426935,431460,
    435925,440332,444684,448983,453232,457432,461587,465698,469766,473794,
    477784,481737,485654,489537,493388,497207,500997,504758,508492,512200,
    515882,519541,523176,526790,530382,533954,537507,541042,544559,548059,
    551544,555014,558469,561911,565339,568756,572161,575556,578940,582315,
    585681,589039,592389,595732,599069,602400,605726,609047,612364,615678,
    618989,622297,625604,628909,632213,635518,638822,642128,645435,648743,
    652055,655369,658687,662009,665335,668667,672004,675348,678698,682056,
    685422,688796,692179,695572,698976,702390,705815,709252,712703,716166,
    719643,723135,726642,730165,733705,737261,740836,744430,748042,751676,
    755330,759006,762704,766426,770172,773943,777741,781565,785418,789299,
    793210,797152,801126,805133,809175,813252,817365,821517,825707,829938,
    834211,838527,842889,847296,851751,856256,860812,865421,870086,874806,
    879586,884427,889331,894300,899337,904444,909623,914879,920212,925627,
    931125,936712,942389,948160,954030,960002,966079,972268,978571,984994,
    991542,998220,1005034,1011989,1019091,1026344,1033755,1041328,1049071,1056988,
    1065088,1073377,1081862,1090552,1099454,1108579,1117934,1127530,1137378,1147488,
    1157873,1168544,1179517,1190804,1202422,1214387,1226716,1239429,1252545,1266086,
    1280076,1294541,1309507,1325005,1341066,1357726,1375022,1392997,1411696,1431169,
    1451470,1472660,1494807,1517984,1542273,1567767,1594568,1622793,1652571,1684052,
    1717402,1752816,1790516,1830757,1873840,1920114,1969996,2023978,2082656,2146753,
    2217157,2294975,2381608,2478857,2589081,2715451,2862337,3035967,3245585,3505632,
    3840228,4293505,4957713,6071933,8587010]

theorem root_check : check 255 0 roots = true := by decide +kernel

theorem rate {h : ℕ} {X d : ℕ → ℝ} (hpos : 0 < h)
    (init : X 0 = 0) (mono : Monotone X) (steps : StepBounds h X d) :
    35868365 ≤ X (256*h) :=
  run steps mono hpos (i:=0) (by simp) (by simp [init]) root_check

theorem doubling {ε : ℝ} (h : 0 ≤ ε) :
    min (2*ε) (1/2) ≤ 1-Real.exp (-((7424*35868365/(256*1000000)/(11600/31))*ε)) := by
  apply Doubling.double _ h
  linarith only [Real.log_two_lt_d9]

#print axioms root_check
#print axioms rate
#print axioms doubling

#print axioms single
#print axioms jump
#print axioms run
end
end MIPStar.Connes.Dinur.Block
