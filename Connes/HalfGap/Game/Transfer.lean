import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.CutoffPenalty
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The assumption Test states the
direct-trial inequalities for a specified row of the inspection. -/
namespace MIPStar.Connes.Dinur.HalfGapRun
open Sieve Real Finset Transfer
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def c0 : Sieve.Row := ⟨⟨92215836,94497834,90636882,69340385,121614320,357213000⟩,118466791/125000000000,3696942581/1000000000,19915363/100000000⟩

def b0 : Sieve.Bound := ⟨c0.base,565509174⟩

def r0 : Rates := ⟨682729962796417251/1000000000000000000,0,0,2401563/25000000,by norm_num,by norm_num,by norm_num,by norm_num⟩

def a0 : Price := ⟨18138533000/25219139,100000000000/75657417,31771/20000000⟩

theorem ok0 : c0.Ok r0 a0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [c0,Sieve.Pattern.Fit,den]
  · norm_num [c0]
  · constructor <;> norm_num [H,B,r0,a0,c0]

private theorem ready0 : b0.Ready 26 69340385 := by
  norm_num [Sieve.Bound.Ready,Safe,b0,c0,den]

private theorem cover0 : b0.Covers c0 2843 := by
  exact ⟨rfl,by norm_num [b0,c0,Sieve.Row.level,den]⟩

private theorem cost0 : c0.cost ≤ 1082128011 := by
  have e := sum_le_exp_of_nonneg (x:=19915363/100000000) (by norm_num) 9
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Sieve.Row.cost c0
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def c1 : Sieve.Row := ⟨⟨58582282,67737892,47385432,72227194,147163733,4818805613⟩,354164367/1000000000000,43661299/40000000,61174251/100000000⟩

def b1 : Sieve.Bound := ⟨c1.base,143068495⟩

def r1 : Rates := ⟨85720261398188497/125000000000000000,0,0,13984129/100000000,by norm_num,by norm_num,by norm_num,by norm_num⟩

def a1 : Price := ⟨1841646240000/954330749,1000000000000/954330749,67183/20000000⟩

theorem ok1 : c1.Ok r1 a1 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [c1,Sieve.Pattern.Fit,den]
  · norm_num [c1]
  · constructor <;> norm_num [H,B,r1,a1,c1]

private theorem ready1 : b1.Ready 26 72227194 := by
  norm_num [Sieve.Bound.Ready,Safe,b1,c1,den]

private theorem cover1 : b1.Covers c1 2843 := by
  exact ⟨rfl,by norm_num [b1,c1,Sieve.Row.level,den]⟩

private theorem cost1 : c1.cost ≤ 2852986264 := by
  have e := sum_le_exp_of_nonneg (x:=61174251/100000000) (by norm_num) 9
  norm_num [sum_range_succ,Nat.factorial] at e
  unfold Sieve.Row.cost c1
  dsimp only
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [e]

def dues (f : Sieve.Count) := b0.due f + b1.due f

def pays (f : Sieve.Count) := b0.paid f + b1.paid f

def totalValue (f : Sieve.Count) := c0.eval 2843 f + c1.eval 2843 f

theorem table : Many.grid dues pays 1030722214 26 = true := by decide +kernel

theorem bound (f : Sieve.Count) : (-1030722214:ℝ) ≤ totalValue f := by
  have cert : Many.Stable 26 2843 dues pays totalValue := (Many.add (Many.single ready0 cover0) (Many.single ready1 cover1))
  simpa using Many.lower cert table f

theorem zero : (8914264974:ℝ) ≤ totalValue 0 := by
  norm_num [totalValue,Sieve.Row.eval,Sieve.Row.level,Sieve.Pattern.prob,Sieve.Pattern.prod,
    Sieve.Pattern.loss,Sieve.Pattern.units,c0,c1,den,total]

theorem right : c0.cost + c1.cost ≤ 3935114275 := by
  linarith only [cost0,cost1]

def Test (S : Finset Sieve.Count) (p : Sieve.Count → ℝ) :=
  c0.Test 2843 S p r0 a0 ∧ c1.Test 2843 S p r1 a1

theorem uncapped {S : Finset Sieve.Count} {p : Sieve.Count → ℝ} (counts : Sieve.Law S p)
    (lo : 0.49 ≤ p 0) (tr : Test S p) : p 0 ≤ (4965836489:ℝ)/9944987188 := by
  obtain ⟨h0,h1⟩ := tr
  have e : (∑ f ∈ S, p f * totalValue f) ≤ 3935114275 := by
    simp only [totalValue,mul_add,sum_add_distrib]
    exact (add_le_add (Sieve.price (by decide : 0 < 2843) counts lo ok0 h0) (Sieve.price (by decide : 0 < 2843) counts lo ok1 h1)).trans right
  have h := Many.dual counts e zero bound (by norm_num)
  linarith only [h]

def qTail : ℝ := 751461/2500000000

def aTail : ℝ := 3668011/10000000000

theorem fit {g x y : ℝ} (hx : x ≤ qTail) (hy : y ≤ aTail)
    (joint : 1-2*(x+y) ≤ g) :
    (998665229:ℝ)/1000000000 ≤ g := by
  unfold qTail at hx
  unfold aTail at hy
  linarith only [hx,hy,joint]

theorem bits :
    2*(1424048+841480) = (4531056:ℕ) ∧
    2*((1424048+7)/8 + (841480+7)/8) = (566382:ℕ) := by decide +kernel

end
end MIPStar.Connes.Dinur.HalfGapRun
