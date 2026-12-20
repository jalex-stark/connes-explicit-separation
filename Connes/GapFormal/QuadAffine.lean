import Connes.GapFormal.QuadBound
import Connes.GapFormal.QuadIncidence
import Mathlib.Data.Sym.Card

/-! costpower.tex eq:quadratic. Pairwise uniform evaluation on affine graphs. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {M F : Type} [Fintype M] [Field F]


/-- Coefficients of an affine function (eq:quadratic). -/
abbrev Aff (M F : Type) := F × (M → F)

/-- Evaluate the linear part of an affine function (eq:quadratic). -/
def linear (l x : M → F) := ∑ j, l j*x j

/-- Evaluate an affine function including its constant (eq:quadratic). -/
def ev (l : Aff M F) (x : M → F) := l.1 + linear l.2 x

/-- Affine evaluation is additive in the coefficients (eq:quadratic). -/
lemma ev_add (l k : Aff M F) (x : M → F) :
    ev (l+k) x = ev l x + ev k x := by
  simp only [ev,linear,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
  ring

/-- Interpolate arbitrary values at two distinct inputs by an affine function (eq:quadratic). -/
theorem two_values {x y : M → F} (ne : x ≠ y) (a b : F) :
    ∃ l : Aff M F, ev l x = a ∧ ev l y = b := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  let m := (a-b)/(x i-y i)
  refine ⟨(b-m*y i,fun j => if i = j then m else 0),?_⟩
  have e : m*(x i-y i) = a-b := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  simp only [ev,linear,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  constructor
  · linear_combination e
  · ring

variable [Fintype F] [DecidableEq M]

/-- Uniform affine coefficients give pairwise uniform evaluations (eq:quadratic). -/
theorem graph_law : Letters (Draw.uniform (Aff M F)) (fun t i => ev i t) := by
  constructor
  · intro x f
    refine Lists.push (fun i : Aff M F => ev i x) (fun a b => ev_add a b x) ?_ f
    intro b
    exact ⟨(b,0),by simp [ev,linear]⟩
  · intro x y ne f
    rw [← uniform_prod (fun z : F × F => f z.1 z.2)]
    refine Lists.push (fun i : Aff M F => (ev i x,ev i y)) ?_ ?_
      (fun z => f z.1 z.2)
    · exact fun i j => Prod.ext (ev_add i j x) (ev_add i j y)
    · rintro ⟨a,b⟩
      obtain ⟨l,e,g⟩ := two_values ne a b
      exact ⟨l,Prod.ext e g⟩

#print axioms two_values
#print axioms graph_law
end MIPStar.GapFormal.Power
