import Connes.GapFormal.InspectionCap
import Connes.GapFormal.Draw

/-! Dinur/paper/costscaleprice.tex sec:scaleprice. The six same-trial
weights and the independent triple. The first five active roles are
P, J, A, C and B. The pilot I and the independent draws are never inspected. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Connes.Dinur
set_option maxHeartbeats 1000000

/-- The three non-prefix formats have positive independent mass (sec:scaleprice). -/
inductive Style where
  | line | batch | full | short
deriving DecidableEq, Fintype

/-! Exact terminal scores in units of the complete slot distribution. -/
namespace W
/-- Physical mass of the two-line test (sec:scaleprice). -/
def P : ℝ := 55823739/100000000
/-- Physical mass of the line and batch test (sec:scaleprice). -/
def J : ℝ := 24858731/100000000
/-- Mass of the uninspected batch pilot (sec:scaleprice). -/
def I : ℝ := 2838088/100000000
/-- Physical mass of the line and full-prompt test (sec:scaleprice). -/
def A : ℝ := 2173013/100000000
/-- Physical mass of the full and prefix test (sec:scaleprice). -/
def C : ℝ := 10630397/100000000
/-- Physical mass of the cross comparison of full prompts (sec:scaleprice). -/
def B : ℝ := 1134719/100000000
/-- Combined mass to redistribute between independent lines and batches (sec:scaleprice). -/
def both : ℝ := (1637337+401841)/100000000
/-- Mass of full prompts in the independent component (sec:scaleprice). -/
def F : ℝ := 502135/100000000

/-- Mixed line probability. This replaces the raw split of entries 7 and 8 (sec:scaleprice). -/
def u : ℝ := 2584773906048768722/3219138731732081163
/-- Independent line mass after applying the revised split (sec:scaleprice). -/
def L := both*u
/-- Independent batch mass after applying the revised split (sec:scaleprice). -/
def R := both*(1-u)
/-- Total independent prompt mass (sec:scaleprice). -/
def ind := both+F
/-- Total mass of the five roles subject to inspection (sec:scaleprice). -/
def work := P+J+A+C+B
/-- Unnormalized mass of a position remaining after inspection (sec:scaleprice). -/
def U (q : ℝ) := q*work+I+ind

/-- Style distribution of one independent prompt (sec:scaleprice). -/
def ν : Style → ℝ
  | .line => L/ind
  | .batch => R/ind
  | .full => F/ind
  | .short => 0

/-- Marginal mass of each style before normalizing the skipped law (sec:scaleprice). -/
def h (q : ℝ) : Style → ℝ
  | .line => q*(P+(J+A)/2)+L
  | .batch => I+q*(J/2)+R
  | .full => q*((A+C)/2+B)+F
  | .short => q*(C/2)

/-- Ratio relative to the unnormalized law. Multiply by U on the fresh slot (sec:scaleprice). -/
def d (q : ℝ) (t : Style) := ν t / h q t
/-- Symmetric average of the two endpoint density ratios (sec:scaleprice). -/
def mid (q : ℝ) (i j : Style) := (d q i + d q j)/2

/-- All physical weights and both grouped masses are positive (sec:scaleprice). -/
theorem positive : 0 < P ∧ 0 < J ∧ 0 < I ∧ 0 < A ∧ 0 < C ∧ 0 < B ∧
    0 < L ∧ 0 < R ∧ 0 < F ∧ 0 < ind ∧ 0 < work := by
  norm_num [P,J,I,A,C,B,L,R,F,ind,both,u,work]

/-- The unmodified slot has unit mass (sec:scaleprice). -/
theorem total : U 1 = 1 := by
  norm_num [U,work,ind,P,J,I,A,C,B,both,F]

/-- Independent style probabilities sum to one (sec:scaleprice). -/
theorem ν_sum : ν .line + ν .batch + ν .full = 1 := by
  norm_num [ν,L,R,F,ind,both,u]

/-- All independent style weights are nonnegative (sec:scaleprice). -/
theorem ν_pos (i : Style) : 0 ≤ ν i := by
  cases i <;> norm_num [ν,L,R,F,ind,both,u]

/-- Every style has positive remaining mass at positive skip rate (sec:scaleprice). -/
theorem h_pos {q : ℝ} (hq : 0 < q) (i : Style) : 0 < h q i := by
  obtain ⟨p,j,_,a,c,b,l,z,f,_,_⟩ := positive
  have hi : 0 < I := positive.2.2.1
  cases i <;> unfold h <;> positivity

/-- The remaining mass is positive (sec:scaleprice). -/
theorem U_pos {q : ℝ} (hq : 0 ≤ q) : 0 < U q := by
  obtain ⟨_,_,i,_,_,_,_,_,_,f,b⟩ := positive
  unfold U
  positivity

/-- The symmetric density ratio is nonnegative (sec:scaleprice). -/
theorem mid_nn {q : ℝ} (hq : 0 < q) (i j : Style) : 0 ≤ mid q i j :=
  div_nonneg (add_nonneg (div_nonneg (ν_pos _) (h_pos hq _).le)
    (div_nonneg (ν_pos _) (h_pos hq _).le)) (by norm_num)

/-- The density ratio recovers the independent style weight (sec:scaleprice). -/
theorem apply_density {q : ℝ} (hq : 0 < q) (i : Style) :
    h q i*d q i = ν i := mul_div_cancel₀ _ (h_pos hq i).ne'

/-- Conditional second moment on two independent prompts (sec:scaleprice). -/
def moment (q : ℝ) :=
  let a := d q .line
  let b := d q .batch
  let c := d q .full
  (ν .line*a^2+ν .batch*b^2+ν .full*c^2+
      (ν .line*a+ν .batch*b+ν .full*c)^2)/2

/-- Before integrating out the hidden role, skip weight times the midpoint (sec:scaleprice). -/
def second (q : ℝ) :=
  q^2*(P*(mid q .line .line)^2 + J*(mid q .line .batch)^2 +
    A*(mid q .line .full)^2 + C*(mid q .full .short)^2 + B*(mid q .full .full)^2) +
    I*(mid q .batch .batch)^2 + ind*moment q

/-- The true variance under each inspection row fits its count certificate (sec:scaleprice). -/
theorem row_variance (i : Fin 3) :
    second (SecantRun.cuts i).q - 1 ≤ (SecantRun.rates i).var := by
  open SecantRun in
    fin_cases i <;> norm_num [second,mid,moment,d,h,ν,P,J,A,C,B,I,ind,L,R,F,both,u,
      cuts,rates,r0,r1,r2,c0,c1,c2,Inspect.Row.q,Inspect.den]

#print axioms total
#print axioms apply_density
#print axioms row_variance
end W
end MIPStar.GapFormal.ScalePrice
