import Connes.GapFormal.ScaleWeights

/-! Dinur/paper/costdirect.tex sec:direct, costreuse.tex sec:reuse and costscaleprice.tex
sec:scaleprice. Start with oriented same-trial draws. Each is then assigned to the physical
players by a fair coin. No tag is added to a question. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]

/-- Send either order to the physical players, averaging after forming the pair. This preserves
all correlations inside the pair (sec:direct). -/
def fair (p : Draw (X × X)) : Draw (X × X) where
  w i := (p.w i+p.w i.swap)/2
  pos i := div_nonneg (add_nonneg (p.pos _) (p.pos _)) (by norm_num)
  total := by
    rw [← sum_div,sum_add_distrib,p.total,
      show ∑ i : X × X, p.w i.swap = ∑ i, p.w i from Equiv.sum_comp (Equiv.prodComm X X) p.w,
      p.total]
    norm_num

/-- Evaluate a fair orientation by averaging both orders of an observable (sec:direct). -/
lemma fair_E (p : Draw (X × X)) (f : X × X → ℝ) :
    (fair p).E f = (p.E f + p.E (fun i => f i.swap))/2 := by
  have h : ∑ i, p.w i.swap * f i = ∑ i, p.w i * f i.swap :=
    Equiv.sum_comp (Equiv.prodComm X X) (fun i => p.w i*f i.swap)
  simp only [Draw.E,fair,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,h]

/-- First marginal i and second marginal j for an oriented joint law (sec:direct). -/
structure Marginals (p : Draw (X × X)) (i j : Draw X) : Prop where
  left : ∀ f, p.E (fun z => f z.1) = i.E f
  right : ∀ f, p.E (fun z => f z.2) = j.E f

/-- Either original marginal contributes half of the fair first marginal (sec:direct). -/
lemma Marginals.fair_left {p : Draw (X × X)} {i j : Draw X} (h : Marginals p i j)
    (f : X → ℝ) : (fair p).E (fun z => f z.1) = (i.E f + j.E f)/2 := by
  rw [fair_E,h.left]
  exact congrArg (fun x => (i.E f + x)/2) (h.right f)

/-- Exchanging players preserves the fairly oriented law (sec:direct). -/
lemma fair_swap (p : Draw (X × X)) (f : X × X → ℝ) :
    (fair p).E (fun i => f i.swap) = (fair p).E f := by
  rw [fair_E,fair_E,add_comm]
  rfl

/-- The six oriented laws already include the uniform choice of endpoint where applicable. The
prefix includes its own uniform stage index (sec:direct). -/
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
just as on A and C (sec:direct). -/
structure Valid : Prop where
  p : Marginals m.P (m.side .line) (m.side .line)
  j : Marginals m.J (m.side .line) (m.side .batch)
  i : Marginals m.I (m.side .batch) (m.side .batch)
  a : Marginals m.A (m.side .line) (m.side .full)
  c : Marginals m.C (m.side .full) (m.side .short)
  b : ∀ f, (fair m.B).E (fun z => f z.1) = (m.side .full).E f

/-- The unchanged independent law on an individual side (sec:direct). -/
def ν : Draw X where
  w i := W.ν .line*(m.side .line).w i + W.ν .batch*(m.side .batch).w i +
    W.ν .full*(m.side .full).w i
  pos i := add_nonneg (add_nonneg (mul_nonneg (W.ν_pos _) ((m.side _).pos _))
    (mul_nonneg (W.ν_pos _) ((m.side _).pos _)))
    (mul_nonneg (W.ν_pos _) ((m.side _).pos _))
  total := by
    simp only [sum_add_distrib,← Finset.mul_sum,BridgeJoin.Law.total,mul_one,W.ν_sum]

/-- Expand the independent prompt average over the three supported styles (sec:direct). -/
lemma nu_E (f : X → ℝ) :
    m.ν.E f = W.ν .line*(m.side .line).E f + W.ν .batch*(m.side .batch).E f +
      W.ν .full*(m.side .full).E f := by
  simp only [Draw.E,ν,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Pair two independent prompts with the common marginal (sec:direct). -/
def independent := m.ν.product m.ν

/-- The first independent prompt has the prescribed marginal (sec:direct). -/
lemma ind_left (f : X → ℝ) : m.independent.E (fun z => f z.1) = m.ν.E f := by
  simp only [independent,Draw.product_E,Draw.const]

/-- The two independent prompts are exchangeable (sec:direct). -/
lemma ind_swap (f : X × X → ℝ) :
    m.independent.E (fun z => f z.swap) = m.independent.E f := by
  rw [independent,Draw.product_E,Draw.product_E]
  exact m.ν.flip m.ν (fun x y => f (y,x))

#print axioms nu_E
#print axioms ind_swap
end Menu
#print axioms fair_E
end MIPStar.GapFormal.ScalePrice
