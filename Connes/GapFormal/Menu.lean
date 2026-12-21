import Connes.GapFormal.Draw
import Connes.Dinur.SecantTransfer

/-! Dinur/paper/costscaleprice.tex sec:scaleprice. The six same-trial
weights and the independent triple. The first five active roles are
P, J, A, C and B. The pilot I and the independent draws are never inspected. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice

section
open Connes.Dinur
set_option maxHeartbeats 1000000

/-- The three non-prefix formats have positive independent mass. -/
inductive Style where
  | line | batch | full | short
deriving DecidableEq, Fintype

/-! Exact terminal scores in units of the complete slot distribution. -/
namespace W
/-- Physical mass of the two-line test. -/
def P : ℝ := 55823739/100000000
/-- Physical mass of the line and batch test. -/
def J : ℝ := 24858731/100000000
/-- Mass of the uninspected batch pilot. -/
def I : ℝ := 2838088/100000000
/-- Physical mass of the line and full-prompt test. -/
def A : ℝ := 2173013/100000000
/-- Physical mass of the full and prefix test. -/
def C : ℝ := 10630397/100000000
/-- Physical mass of the cross comparison of full prompts. -/
def B : ℝ := 1134719/100000000
/-- Combined mass to redistribute between independent lines and batches. -/
def both : ℝ := (1637337+401841)/100000000
/-- Mass of full prompts in the independent component. -/
def F : ℝ := 502135/100000000

/-- Mixed line probability. This replaces the raw split of entries 7 and 8. -/
def u : ℝ := 2584773906048768722/3219138731732081163
/-- Independent line mass after applying the revised split. -/
def L := both*u
/-- Independent batch mass after applying the revised split. -/
def R := both*(1-u)
/-- Total independent prompt mass. -/
def ind := both+F
/-- Total mass of the five roles subject to inspection. -/
def work := P+J+A+C+B
/-- Unnormalized mass of a position remaining after inspection. -/
def U (q : ℝ) := q*work+I+ind

/-- Style distribution of one independent prompt. -/
def ν : Style → ℝ
  | .line => L/ind
  | .batch => R/ind
  | .full => F/ind
  | .short => 0

/-- Marginal mass of each style before normalizing the skipped law. -/
def h (q : ℝ) : Style → ℝ
  | .line => q*(P+(J+A)/2)+L
  | .batch => I+q*(J/2)+R
  | .full => q*((A+C)/2+B)+F
  | .short => q*(C/2)

/-- Ratio relative to the unnormalized law. Multiply by U on the fresh slot. -/
def d (q : ℝ) (t : Style) := ν t / h q t
/-- Symmetric average of the two endpoint density ratios. -/
def mid (q : ℝ) (i j : Style) := (d q i + d q j)/2

/-- All physical weights and both grouped masses are positive. -/
theorem positive : 0 < P ∧ 0 < J ∧ 0 < I ∧ 0 < A ∧ 0 < C ∧ 0 < B ∧
    0 < L ∧ 0 < R ∧ 0 < F ∧ 0 < ind ∧ 0 < work := by
  norm_num [P,J,I,A,C,B,L,R,F,ind,both,u,work]

/-- The unmodified slot has unit mass. -/
theorem total : U 1 = 1 := by
  norm_num [U,work,ind,P,J,I,A,C,B,both,F]

/-- Independent style probabilities sum to one. -/
theorem ν_sum : ν .line + ν .batch + ν .full = 1 := by
  norm_num [ν,L,R,F,ind,both,u]

/-- All independent style weights are nonnegative. -/
theorem ν_pos (i : Style) : 0 ≤ ν i := by
  cases i <;> norm_num [ν,L,R,F,ind,both,u]

/-- Every style has positive remaining mass at positive skip rate. -/
theorem h_pos {q : ℝ} (hq : 0 < q) (i : Style) : 0 < h q i := by
  obtain ⟨p,j,_,a,c,b,l,z,f,_,_⟩ := positive
  have hi : 0 < I := positive.2.2.1
  cases i <;> unfold h <;> positivity

/-- The remaining mass is positive. -/
theorem U_pos {q : ℝ} (hq : 0 ≤ q) : 0 < U q := by
  obtain ⟨_,_,i,_,_,_,_,_,_,f,b⟩ := positive
  unfold U
  positivity

/-- The symmetric density ratio is nonnegative. -/
theorem mid_nn {q : ℝ} (hq : 0 < q) (i j : Style) : 0 ≤ mid q i j :=
  div_nonneg (add_nonneg (div_nonneg (ν_pos _) (h_pos hq _).le)
    (div_nonneg (ν_pos _) (h_pos hq _).le)) (by norm_num)

/-- The density ratio recovers the independent style weight. -/
theorem apply_density {q : ℝ} (hq : 0 < q) (i : Style) :
    h q i*d q i = ν i := mul_div_cancel₀ _ (h_pos hq i).ne'

/-- Conditional second moment on two independent prompts. -/
def moment (q : ℝ) :=
  let a := d q .line
  let b := d q .batch
  let c := d q .full
  (ν .line*a^2+ν .batch*b^2+ν .full*c^2+
      (ν .line*a+ν .batch*b+ν .full*c)^2)/2

/-- Before integrating out the hidden role, skip weight times the midpoint. -/
def second (q : ℝ) :=
  q^2*(P*(mid q .line .line)^2 + J*(mid q .line .batch)^2 +
    A*(mid q .line .full)^2 + C*(mid q .full .short)^2 + B*(mid q .full .full)^2) +
    I*(mid q .batch .batch)^2 + ind*moment q

/-- The true variance under each inspection row fits its count certificate. -/
theorem row_variance (i : Fin 3) :
    second (SecantRun.cuts i).q - 1 ≤ (SecantRun.rates i).var := by
  open SecantRun in
    fin_cases i <;> norm_num [second,mid,moment,d,h,ν,P,J,A,C,B,I,ind,L,R,F,both,u,
      cuts,rates,r0,r1,r2,c0,c1,c2,Inspect.Row.q,Inspect.den]

end W

end

/-! Dinur/paper/costdirect.tex sec:direct, costreuse.tex sec:reuse and costscaleprice.tex
sec:scaleprice. Start with oriented same-trial draws. Each is then assigned to the physical
players by a fair coin. No tag is added to a question. -/
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]

section

/-- Send either order to the physical players, averaging after forming the pair. This preserves
all correlations inside the pair. -/
def fair (p : Draw (X × X)) : Draw (X × X) where
  w i := (p.w i+p.w i.swap)/2
  pos i := div_nonneg (add_nonneg (p.pos _) (p.pos _)) (by norm_num)
  total := by
    rw [← sum_div,sum_add_distrib,p.total,
      show ∑ i : X × X, p.w i.swap = ∑ i, p.w i from Equiv.sum_comp (Equiv.prodComm X X) p.w,
      p.total]
    norm_num

/-- Evaluate a fair orientation by averaging both orders of an observable. -/
lemma fair_E (p : Draw (X × X)) (f : X × X → ℝ) :
    (fair p).E f = (p.E f + p.E (fun i => f i.swap))/2 := by
  have h : ∑ i, p.w i.swap * f i = ∑ i, p.w i * f i.swap :=
    Equiv.sum_comp (Equiv.prodComm X X) (fun i => p.w i*f i.swap)
  simp only [Draw.E,fair,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,h]

/-- First marginal i and second marginal j for an oriented joint law. -/
structure Marginals (p : Draw (X × X)) (i j : Draw X) : Prop where
  left : ∀ f, p.E (fun z => f z.1) = i.E f
  right : ∀ f, p.E (fun z => f z.2) = j.E f

/-- Either original marginal contributes half of the fair first marginal. -/
lemma Marginals.fair_left {p : Draw (X × X)} {i j : Draw X} (h : Marginals p i j)
    (f : X → ℝ) : (fair p).E (fun z => f z.1) = (i.E f + j.E f)/2 := by
  rw [fair_E,h.left]
  exact congrArg (fun x => (i.E f + x)/2) (h.right f)

/-- Exchanging players preserves the fairly oriented law. -/
lemma fair_swap (p : Draw (X × X)) (f : X × X → ℝ) :
    (fair p).E (fun i => f i.swap) = (fair p).E f := by
  rw [fair_E,fair_E,add_comm]
  rfl

/-- The six oriented laws already include the uniform choice of endpoint where applicable. The
prefix includes its own uniform stage index. -/
structure Menu (X : Type) [Fintype X] where
  side : Style → Draw X
  P : Draw (X × X)
  J : Draw (X × X)
  I : Draw (X × X)
  A : Draw (X × X)
  C : Draw (X × X)
  B : Draw (X × X)

namespace Menu
variable (m : Menu X)

/-- B always has X in the first position and Y in the second. The full marginal is their average,
just as on A and C. -/
structure Valid : Prop where
  p : Marginals m.P (m.side .line) (m.side .line)
  j : Marginals m.J (m.side .line) (m.side .batch)
  i : Marginals m.I (m.side .batch) (m.side .batch)
  a : Marginals m.A (m.side .line) (m.side .full)
  c : Marginals m.C (m.side .full) (m.side .short)
  b : ∀ f, (fair m.B).E (fun z => f z.1) = (m.side .full).E f

/-- The unchanged independent law on an individual side. -/
def ν : Draw X where
  w i := W.ν .line*(m.side .line).w i + W.ν .batch*(m.side .batch).w i +
    W.ν .full*(m.side .full).w i
  pos i := add_nonneg (add_nonneg (mul_nonneg (W.ν_pos _) ((m.side _).pos _))
    (mul_nonneg (W.ν_pos _) ((m.side _).pos _)))
    (mul_nonneg (W.ν_pos _) ((m.side _).pos _))
  total := by
    simp only [sum_add_distrib,← Finset.mul_sum,BridgeJoin.Law.total,mul_one,W.ν_sum]

/-- Expand the independent prompt average over the three supported styles. -/
lemma nu_E (f : X → ℝ) :
    m.ν.E f = W.ν .line*(m.side .line).E f + W.ν .batch*(m.side .batch).E f +
      W.ν .full*(m.side .full).E f := by
  simp only [Draw.E,ν,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Pair two independent prompts with the common marginal. -/
def independent := m.ν.product m.ν

/-- The first independent prompt has the prescribed marginal. -/
lemma ind_left (f : X → ℝ) : m.independent.E (fun z => f z.1) = m.ν.E f := by
  simp only [independent,Draw.product_E,Draw.const]

/-- The two independent prompts are exchangeable. -/
lemma ind_swap (f : X × X → ℝ) :
    m.independent.E (fun z => f z.swap) = m.independent.E f := by
  rw [independent,Draw.product_E,Draw.product_E]
  exact m.ν.flip m.ν (fun x y => f (y,x))

end Menu

end

/-! Dinur/paper/costrest.tex eq:inspect and costscaleprice.tex. Integrate
out all roles and define the actual question-pair game. -/
namespace Menu

variable (m : Menu X)

/-- Visible weight contributed by the five active roles. -/
def act (z : X × X) :=
  W.P*(fair m.P).w z + W.J*(fair m.J).w z + W.A*(fair m.A).w z +
    W.C*(fair m.C).w z + W.B*(fair m.B).w z

/-- Visible weight of the pilot and independent draws. -/
def idle (z : X × X) := W.I*(fair m.I).w z + W.ind*m.independent.w z

/-- Visible pair weight after discounting the active roles. -/
def raw (q : ℝ) (z : X × X) := q*m.act z + m.idle z

/-- Unnormalized expectation under the discounted law. -/
def integrate (q : ℝ) (f : X × X → ℝ) := ∑ z, m.raw q z * f z

/-- Active pair weights are nonnegative. -/
lemma act_nn (z) : 0 ≤ m.act z := by
  obtain ⟨p,j,_,a,c,b,_⟩ := W.positive
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg p.le ((fair _).pos _))
    (mul_nonneg j.le ((fair _).pos _))) (mul_nonneg a.le ((fair _).pos _)))
    (mul_nonneg c.le ((fair _).pos _))) (mul_nonneg b.le ((fair _).pos _))

/-- Idle pair weights are nonnegative. -/
lemma idle_nn (z) : 0 ≤ m.idle z := by
  obtain ⟨_,_,i,_,_,_,_,_,_,h,_⟩ := W.positive
  exact add_nonneg (mul_nonneg i.le ((fair _).pos _)) (mul_nonneg h.le (m.independent.pos _))

/-- A nonnegative active multiplier gives nonnegative visible weights. -/
lemma raw_nn {q : ℝ} (hq : 0 ≤ q) (z) : 0 ≤ m.raw q z :=
  add_nonneg (mul_nonneg hq (m.act_nn _)) (m.idle_nn _)

/-- Separate all oriented role expectations from the independent part. -/
theorem expand (q : ℝ) (f : X × X → ℝ) :
    m.integrate q f =
      q*(W.P*(fair m.P).E f + W.J*(fair m.J).E f + W.A*(fair m.A).E f +
        W.C*(fair m.C).E f + W.B*(fair m.B).E f) +
      (W.I*(fair m.I).E f + W.ind*m.independent.E f) := by
  simp only [integrate,raw,act,idle,Draw.E,add_mul,mul_add,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Summing the visible weights gives the prescribed normalization. -/
theorem normal (q : ℝ) : ∑ z, m.raw q z = W.U q := by
  simpa only [integrate,mul_one,Draw.const,W.U,W.work,add_assoc] using m.expand q (fun _ => 1)

/-- Exchanging players leaves the integrated observable unchanged. -/
lemma reverse (q : ℝ) (f : X × X → ℝ) :
    m.integrate q (fun z => f z.swap) = m.integrate q f := by
  simp only [expand,fair_swap,ind_swap]

/-- Compute the first marginal as a weighted sum over styles. -/
lemma left (h : m.Valid) (q : ℝ) (f : X → ℝ) :
    m.integrate q (fun z => f z.1) =
      W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f := by
  have e : W.ind*m.ν.E f = W.L*(m.side .line).E f +
      W.R*(m.side .batch).E f + W.F*(m.side .full).E f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hn,_⟩ := W.positive
    rw [nu_E,W.ν,W.ν,W.ν,mul_add,mul_add,← mul_assoc,← mul_assoc W.ind (W.R/W.ind),
      ← mul_assoc W.ind (W.F/W.ind),mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne',
      mul_div_cancel₀ _ hn.ne']
  rw [expand,h.p.fair_left,h.j.fair_left,h.a.fair_left,h.c.fair_left,h.b,h.i.fair_left,
    ind_left,e]
  simp only [W.h]
  ring

/-- Compute the second marginal using symmetry of the orientation. -/
lemma right (h : m.Valid) (q : ℝ) (f : X → ℝ) :
    m.integrate q (fun z => f z.2) =
      W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f :=
  (m.reverse q (fun z => f z.1)).trans (m.left h q f)

/-- Game with no role tags. The physical law uses q = 1. -/
def game (V : X → X → D → D → Bool) (q : ℝ) (hq : 0 ≤ q) : Game X X D D where
  w x y := m.raw q (x,y)
  w_nonneg _ _ := m.raw_nn hq _
  V := V

variable (V : X → X → D → D → Bool) (q : ℝ) (hq : 0 ≤ q)

/-- The game total is the remaining slot mass. -/
theorem total : (m.game V q hq).total = W.U q := by
  simpa only [Game.total,game,Fintype.sum_prod_type] using m.normal q

/-- Normalize the visible pair weights to obtain the game law. -/
theorem pair : ∀ x y, (m.game V q hq).μ x y = m.raw q (x,y) / W.U q := by
  intro x y
  rw [Game.μ,m.total]
  rfl

/-- Divide an integrated payoff by the slot mass to obtain its game expectation. -/
theorem avg_game (f : X → X → ℝ) :
    avg (m.game V q hq) f = m.integrate q (fun z => f z.1 z.2) / W.U q := by
  simp only [avg,m.pair,integrate,Fintype.sum_prod_type,div_mul_eq_mul_div,sum_div]

end Menu

end MIPStar.GapFormal.ScalePrice
