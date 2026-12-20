import Connes.Dinur.InspectLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation

/-! Three scalar tests with different Bernoulli inspection rates.
No probabilities for any nonzero count enter the arithmetic checks. -/
namespace MIPStar.Connes.Dinur.SecantRun
open Inspect Real Finset Transfer
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def c0 : Inspect.Row := ⟨5953024300,65288363/250000000000,1145268737/1000000000,15164997/25000000,1240572703⟩
def r0 : Rates := ⟨5111769/5242880,0,0,8576837/100000000,by norm_num,by norm_num,by norm_num,by norm_num⟩
def a0 : Price := ⟨875528585000/235150409,500000000000/235150409,4243/1562500⟩
private theorem ok0 : c0.Ok r0 a0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [c0,den]
  · norm_num [c0]
  · constructor <;> norm_num [H,B,r0,a0,c0]
private theorem cost0 : c0.cost ≤ 774616340 := by
  have e := sum_le_exp_of_nonneg (x:=15164997/25000000) (by norm_num) 9
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Inspect.Row.cost c0
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c1 : Inspect.Row := ⟨5940790700,260631343/1000000000000,572635373/500000000,60734293/100000000,3498704769⟩
def r1 : Rates := ⟨5111769/5242880,0,0,1075643/12500000,by norm_num,by norm_num,by norm_num,by norm_num⟩
def a1 : Price := ⟨1751057170000/469361401,1000000000000/469361401,16983/6250000⟩
private theorem ok1 : c1.Ok r1 a1 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [c1,den]
  · norm_num [c1]
  · constructor <;> norm_num [H,B,r1,a1,c1]
private theorem cost1 : c1.cost ≤ 2182980163 := by
  have e := sum_le_exp_of_nonneg (x:=60734293/100000000) (by norm_num) 9
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Inspect.Row.cost c1
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c2 : Inspect.Row := ⟨9303161800,675180403/1000000000000,773705823/200000000,721621/4000000,309999402⟩
def r2 : Rates := ⟨5111769/5242880,0,0,1315189/25000000,by norm_num,by norm_num,by norm_num,by norm_num⟩
def a2 : Price := ⟨32372091250/22459361,62500000000/22459361,92951/50000000⟩
private theorem ok2 : c2.Ok r2 a2 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [c2,den]
  · norm_num [c2]
  · constructor <;> norm_num [H,B,r2,a2,c2]
private theorem cost2 : c2.cost ≤ 1001285026 := by
  have e := sum_le_exp_of_nonneg (x:=721621/4000000) (by norm_num) 9
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Inspect.Row.cost c2
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def cuts : Fin 3 → Inspect.Row := ![c0, c1, c2]
def rates : Fin 3 → Rates := ![r0, r1, r2]
def prices : Fin 3 → Price := ![a0, a1, a2]

private theorem allRows (g : Fin 3 → ℝ) : ∑ i, g i = g 0 + g 1 + g 2 := by
  simp [Fin.sum_univ_succ]
  ring

theorem checked : ∀ i, (cuts i).Ok (rates i) (prices i) := by
  intro i
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2

private theorem ready : ∀ i, (cuts i).Ready 4048 27 := by
  intro i
  fin_cases i <;> norm_num [cuts, c0, c1, c2, Inspect.Row.Ready, Inspect.Row.level, Inspect.Row.q, den]

private theorem level : ∀ f : ℕ, f ≤ 27 →
    (if f = 0 then 8965191167 else -1033661376 : ℝ) ≤ score 4048 cuts f := by
  intro f h
  unfold score
  rw [allRows]
  change (if f = 0 then 8965191167 else -1033661376 : ℝ) ≤ c0.eval 4048 f + c1.eval 4048 f + c2.eval 4048 f
  interval_cases f <;> norm_num [c0, c1, c2, Inspect.Row.eval, Inspect.Row.level, Inspect.Row.q, den]

theorem bound : (8965191167:ℝ) ≤ score 4048 cuts 0 ∧
      ∀ f, 1 ≤ f → f ≤ 4048 → (-1033661376:ℝ) ≤ score 4048 cuts f := by
  refine ⟨by simpa using level 0 (by decide), ?_⟩
  intro f hf _
  by_cases h : f ≤ 27
  · simpa [show f ≠ 0 by omega] using level f h
  · have u : (-1033661376:ℝ) ≤ score 4048 cuts 27 := by simpa using level 27 le_rfl
    exact u.trans (score_tail ready (by omega))

theorem right : (∑ i, (cuts i).cost) ≤ 3958881529 := by
  rw [allRows]
  change c0.cost + c1.cost + c2.cost ≤ 3958881529
  linarith only [cost0, cost1, cost2]

theorem uncapped {p : ℕ → ℝ} (counts : Counts 4048 p)
    (lo : 0.49 ≤ p 0)
    (tr : ∀ i, (cuts i).Test 4048 4048 p (rates i) (prices i)) :
    p 0 ≤ (4992542905:ℝ)/9998852543 := by
  have h := Inspect.dual (by decide : 0 < 4048) counts lo
    (show ∀ f, 0 < f → f < 1 → p f = 0 from fun f l u => by omega)
    checked tr bound.1 bound.2 right (by norm_num)
  linarith only [h]

theorem from_trials {p : ℕ → ℝ} {s : ℝ} (counts : Counts 4048 p)
    (tr : 0.49 ≤ p 0 → ∀ i, (cuts i).Test 4048 4048 p (rates i) (prices i))
    (tails : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499978 := by
  have e := sum_le_exp_of_nonneg (x:=87/100) (by norm_num) 10
  norm_num [sum_range_succ,Nat.factorial] at e
  have b : (238691/100000:ℝ) ≤ exp (87/100) := by linarith only [e]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 238691/100000) b 10
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(87/100)=87/10 by norm_num] at g
  have tail : exp (-(87/10)) ≤ 1/(238691/100000:ℝ)^10 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    exact g
  by_cases hp : 0.49 ≤ p 0
  · linarith only [tails,tail,uncapped counts hp (tr hp)]
  · linarith only [tails,tail,hp]

theorem bits :
    2*(2060303+1268503) = (6657612:ℕ) ∧
    2*((2060303+7)/8 + (1268503+7)/8) = (832202:ℕ) := by decide +kernel

#print axioms checked
#print axioms bound
#print axioms right
#print axioms uncapped
#print axioms from_trials
#print axioms bits
end
end MIPStar.Connes.Dinur.SecantRun
