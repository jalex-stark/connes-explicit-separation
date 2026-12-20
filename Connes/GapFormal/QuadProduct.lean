import Connes.GapFormal.QuadGraph

/-! costpower.tex eq:quadratic. Compressed quadratic coefficient array indexed by
unordered pairs. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {M F : Type} [Fintype M] [Field F]


variable [DecidableEq M]

/-- One quadratic monomial per unordered pair, including squares (eq:quadratic). -/
def mon (x : M → F) : Sym2 M → F :=
  Sym2.lift ⟨fun i j => x i*x j,fun _ _ => mul_comm _ _⟩

/-- Product of two linear forms, grouped by monomial (eq:quadratic). -/
def coeff (l k : M → F) (s : Sym2 M) :=
  ∑ z : M × M, if Sym2.mk z = s then l z.1*k z.2 else 0

/-- Recover the product of two linear forms from the compressed quadratic coefficients
(eq:quadratic). -/
lemma expand (l k x : M → F) :
    linear (coeff l k) (mon x) = linear l x * linear k x := by
  simp only [linear,coeff,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,mon,Sym2.lift_mk,Fintype.sum_prod_type,
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Linear and quadratic coefficients without the constant term (eq:quadratic). -/
abbrev Tail (M F : Type) := (M → F) × (Sym2 M → F)

/-- Evaluate the linear and quadratic terms of an address (eq:quadratic). -/
def tail (e : Tail M F) (x : M → F) :=
  linear e.1 x + linear e.2 (mon x)

omit [DecidableEq M] in
/-- Linear evaluation preserves addition of coefficient vectors (eq:quadratic). -/
lemma linear_add (a b x : M → F) :
    linear (a+b) x = linear a x + linear b x := by
  simp only [linear,Pi.add_apply,add_mul,sum_add_distrib]

omit [DecidableEq M] in
/-- Tail evaluation preserves addition of addresses (eq:quadratic). -/
lemma tail_add (a b : Tail M F) (x : M → F) :
    tail (a+b) x = tail a x + tail b x := by
  simp only [tail,Prod.fst_add,Prod.snd_add,linear_add]
  ring

/-- Nonconstant coefficients of the product of two affine functions (eq:quadratic). -/
def perturb (l k : Aff M F) : Tail M F :=
  (fun i => l.1*k.2 i + k.1*l.2 i,coeff l.2 k.2)

/-- Realize an arbitrary product of affine forms in this array (eq:quadratic). -/
theorem product (l k : Aff M F) (x : M → F) :
    l.1*k.1 + tail (perturb l k) x = ev l x * ev k x := by
  have e : linear (perturb l k).1 x = l.1*linear k.2 x + k.1*linear l.2 x := by
    simp only [linear,perturb,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [tail,e]
  change _ + (_ + linear (coeff l.2 k.2) (mon x)) = _
  rw [expand,ev,ev]
  ring

#print axioms expand
#print axioms product
end MIPStar.GapFormal.Power
