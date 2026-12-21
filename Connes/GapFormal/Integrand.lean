import Mathlib.LinearAlgebra.Lagrange
import Connes.GapFormal.RimNumber
import Connes.GapFormal.SumStage

/-! Dinur/paper/costdirections.tex and costpacked.tex. Interpolate
arbitrary weights on the full grid, keeping each degree at most 14 (sec:directions). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]

section
variable (E : Fin 15 ↪ F)

/-- Product of univariate Lagrange basis polynomials for one grid node. -/
def cardinal (a : Grid) (z : Point F) :=
  ∏ i, (Lagrange.basis univ E (a i)).eval (z i)

/-- The product basis is a Kronecker delta on the grid. -/
lemma at_node (a b : Grid) :
    cardinal E a (grid E b) = if a = b then 1 else 0 := by
  unfold cardinal grid
  split
  next h =>
    subst b
    exact prod_eq_one fun i _ => Lagrange.eval_basis_self E.injective.injOn (mem_univ _)
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne hi (mem_univ _))

/-- Every cardinal function has individual degree at most fourteen. -/
lemma cardinal_degree (a : Grid) : Individual 14 (cardinal E a) := by
  intro j z
  let k := ∏ i ∈ univ.erase j, (Lagrange.basis univ E (a i)).eval (z i)
  refine ⟨Lagrange.basis univ E (a j)*C k,?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,Lagrange.natDegree_basis E.injective.injOn (mem_univ _),
      card_univ,Fintype.card_fin]
  · intro t
    dsimp only
    rw [eval_mul,eval_C,cardinal,← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])

/-- Extend arbitrary grid values by multivariate product interpolation. -/
def extend (f : Grid → F) (z : Point F) := ∑ a, cardinal E a z*f a

/-- The interpolated function has individual degree at most fourteen. -/
lemma degree (f : Grid → F) : Individual 14 (extend E f) := by
  intro j z
  exact Degree.sum (v:=fun a t => cardinal E a (Function.update z j t)*f a)
    (fun a => (cardinal_degree E a j z).mul (Degree.const 0 (f a)))

/-- Interpolation returns the given values at every grid point. -/
lemma agrees (f : Grid → F) (b : Grid) : extend E f (grid E b) = f b := by
  simp [extend,at_node]

end

/-! Dinur/paper/costpacked.tex. A cubic row may mix all cells,
but may only use scalar powers of a single cell in each summand (sec:packed). -/
open Lists

section

/-- One field element at each record cell. -/
abbrev Record (F : Type) := Cell → F
/-- Four scalar coefficients for each cell's constant through cubic powers. -/
abbrev Coeff (F : Type) := Cell → Fin 4 → F

/-- Sum the cellwise cubic evaluations with their prescribed coefficients. -/
def table (a : Coeff F) (v : Record F) := ∑ i, ∑ k, a i k*v i^k.val

/-- A row is a sum of single-cell polynomials of degree at most three. -/
def Cubic (f : Record F → F) : Prop := ∃ a : Coeff F, ∀ v, table a v = f v

namespace Cubic
variable {f g : Record F → F}

/-- A power through degree three of a single entry is cubic. -/
theorem term (i : Cell) (k : Fin 4) : Cubic (fun v : Record F => v i^k.val) := by
  refine ⟨fun j l => if j = i then if l = k then 1 else 0 else 0,fun v => ?_⟩
  simp [table,ite_mul]

/-- A constant is a cubic row. -/
lemma const (r : F) : Cubic (fun _ => r) := by
  refine ⟨fun j l => if j = 0 then if l = 0 then r else 0 else 0,fun v => ?_⟩
  simp [table,ite_mul]

/-- Reading one record entry is a cubic row. -/
lemma entry (i : Cell) : Cubic (F:=F) (fun v => v i) := by
  simpa using term (F:=F) i 1

/-- Sums of two cubic rows stay cubic. -/
lemma add (a : Cubic f) (b : Cubic g) : Cubic (fun v => f v+g v) := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,k⟩ := b
  exact ⟨fun i j => A i j+B i j,fun v => by
    simp only [← h,← k,table,add_mul,sum_add_distrib]⟩

/-- Scalar multiplication preserves the cubic row form. -/
lemma scale (r : F) (a : Cubic f) : Cubic (fun v => r*f v) := by
  obtain ⟨A,h⟩ := a
  exact ⟨fun i j => r*A i j,fun v => by simp only [← h,table,mul_assoc,Finset.mul_sum]⟩

/-- A finite sum of cubic rows is cubic. -/
lemma sum {I : Type} [Fintype I] {u : I → Record F → F}
    (h : ∀ i, Cubic (u i)) : Cubic (fun v => ∑ i, u i v) := by
  choose A b using h
  refine ⟨fun i j => ∑ t, A t i j,fun v => ?_⟩
  simp only [← b,table,Finset.sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun t i => ∑ k, A t i k*v i^k.val)]
  exact sum_congr rfl fun i _ => sum_comm

/-- A linear functional of a family of cubic rows is cubic. -/
lemma linear {I : Type} [Fintype I] {u : Record F → I → F}
    (h : ∀ i, Cubic (fun x => u x i)) (m : (I → F) →ₗ[F] F) :
    Cubic (fun x => m (u x)) := by
  classical
  have e (x) : m (u x) = ∑ i, m (Pi.single i 1)*u x i := by
    conv_lhs => rw [pi_eq_sum_univ' (u x)]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  simp_rw [e]
  exact sum (u:=fun i x => m (Pi.single i 1)*u x i) fun i => scale _ (h i)

end Cubic

end

/-! Distribute the cubic coefficients to
the chosen nodes of the full grid. Linearity allows the equivalent
formula as a sum of cardinal functions with zero unused weights (sec:packed). -/
variable (E : Fin 15 ↪ F) (p : Cell ↪ Grid) (a : Coeff F) (f : Point F → F)

/-- Read the selected grid cells of a point function as a record. -/
def restrict : Record F := fun i => f (grid E (p i))

/-- Place each cell's cubic on its cardinal interpolation function. -/
def integrand (z : Point F) (r : F) :=
  ∑ i, cardinal E (p i) z * ∑ k : Fin 4, a i k*r^k.val

/-- The integrand's grid sum equals the cubic on the restricted record. -/
theorem total :
    (∑ u, integrand E p a (grid E u) (f (grid E u))) = table a (restrict E p f) := by
  unfold integrand
  rw [sum_comm]
  simp [at_node,table,restrict]

/-- The interpolated cubic of an individual-degree-fourteen function has individual degree at
most 56. -/
theorem small (h : Individual 14 f) :
    Individual 56 (fun z => integrand E p a z (f z)) := by
  intro j z
  refine Degree.sum (v:=fun i t => cardinal E (p i) (Function.update z j t) *
    ∑ k : Fin 4, a i k*f (Function.update z j t)^k.val) fun i => ?_
  refine (cardinal_degree E (p i) j z).mul (m:=42) ?_
  refine Degree.sum (v:=fun k t => a i k * f (Function.update z j t)^k.val) fun k => ?_
  exact ((Degree.const 0 (a i k)).mul ((h j z).pow k.val)).mono (by omega)

variable {f} (h : Individual 14 f)

/-- Partial sums of the interpolated cubic on the challenge path. -/
def sumAt (f : Point F → F) (z : Point F) :=
  claims E (fun y => integrand E p a y (f y)) z

/-- Choose a degree-56 coefficient report at each visible prefix. -/
def report (h : Individual 14 f) (j : Fin 18) (u : Past F j) :=
  (reportable E j _ u (small E p a f h)).choose

/-- Sum a report over the fifteen interpolation nodes. -/
def checksum (v : Report F) := ∑ i, evalAt (n:=56) (E i) v

/-- The initial claim is the selected cubic row evaluated on the record. -/
lemma first (z) : sumAt E p a f z 0 = table a (restrict E p f) :=
  (initial ..).trans (total ..)

/-- The last claim is the local integrand value. -/
lemma last (z) : sumAt E p a f z (Fin.last 18) = integrand E p a z (f z) := terminal ..

/-- Summing the stage report recovers its incoming claim. -/
lemma pre (z : Point F) (j : Fin 18) :
    sumAt E p a f z j.castSucc = checksum E (report E p a h j (past j z)) := by
  rw [sumAt,prior]
  exact sum_congr rfl fun i _ =>
    ((reportable E j _ _ (small E p a f h)).choose_spec (E i)).symm

/-- Evaluating the stage report at the next challenge recovers its outgoing claim. -/
lemma post (z : Point F) (j : Fin 18) :
    sumAt E p a f z j.succ = evalAt (n:=56) (z j) (report E p a h j (past j z)) :=
  (current ..).trans ((reportable E j _ _ (small E p a f h)).choose_spec (z j)).symm

end MIPStar.GapFormal.ScalePrice.SumTest
