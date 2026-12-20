import Connes.GapFormal.SumStage
import Connes.GapFormal.CubicRows

/-! Dinur/paper/costpacked.tex. Distribute the cubic coefficients to
the chosen nodes of the full grid. Linearity allows the equivalent
formula as a sum of cardinal functions with zero unused weights. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists
variable (E : Fin 15 ↪ F) (p : Cell ↪ Grid) (a : Coeff F) (f : Point F → F)

/-- Read the selected grid cells of a point function as a record (sec:packed). -/
def restrict : Record F := fun i => f (grid E (p i))

/-- Place each cell's cubic on its cardinal interpolation function (sec:packed). -/
def integrand (z : Point F) (r : F) :=
  ∑ i, cardinal E (p i) z * ∑ k : Fin 4, a i k*r^k.val

/-- The integrand's grid sum equals the cubic on the restricted record (sec:packed). -/
theorem total :
    (∑ u, integrand E p a (grid E u) (f (grid E u))) = table a (restrict E p f) := by
  unfold integrand
  rw [sum_comm]
  simp [at_node,table,restrict]

/-- The interpolated cubic of an individual-degree-fourteen function has individual degree at
most 56 (sec:packed). -/
theorem small (h : Individual 14 f) :
    Individual 56 (fun z => integrand E p a z (f z)) := by
  intro j z
  refine Degree.sum (v:=fun i t => cardinal E (p i) (Function.update z j t) *
    ∑ k : Fin 4, a i k*f (Function.update z j t)^k.val) fun i => ?_
  refine (cardinal_degree E (p i) j z).mul (m:=42) ?_
  refine Degree.sum (v:=fun k t => a i k * f (Function.update z j t)^k.val) fun k => ?_
  exact ((Degree.const 0 (a i k)).mul ((h j z).pow k.val)).mono (by omega)

variable {f} (h : Individual 14 f)

/-- Partial sums of the interpolated cubic on the challenge path (sec:packed). -/
def sumAt (f : Point F → F) (z : Point F) :=
  claims E (fun y => integrand E p a y (f y)) z

/-- Choose a degree-56 coefficient report at each visible prefix (sec:packed). -/
def report (h : Individual 14 f) (j : Fin 18) (u : Past F j) :=
  (reportable E j _ u (small E p a f h)).choose

/-- Sum a report over the fifteen interpolation nodes (sec:packed). -/
def checksum (v : Report F) := ∑ i, evalAt (n:=56) (E i) v

/-- The initial claim is the selected cubic row evaluated on the record (sec:packed). -/
lemma first (z) : sumAt E p a f z 0 = table a (restrict E p f) :=
  (initial ..).trans (total ..)

/-- The last claim is the local integrand value (sec:packed). -/
lemma last (z) : sumAt E p a f z (Fin.last 18) = integrand E p a z (f z) := terminal ..

/-- Summing the stage report recovers its incoming claim (sec:packed). -/
lemma pre (z : Point F) (j : Fin 18) :
    sumAt E p a f z j.castSucc = checksum E (report E p a h j (past j z)) := by
  rw [sumAt,prior]
  exact sum_congr rfl fun i _ =>
    ((reportable E j _ _ (small E p a f h)).choose_spec (E i)).symm

/-- Evaluating the stage report at the next challenge recovers its outgoing claim (sec:packed). -/
lemma post (z : Point F) (j : Fin 18) :
    sumAt E p a f z j.succ = evalAt (n:=56) (z j) (report E p a h j (past j z)) :=
  (current ..).trans ((reportable E j _ _ (small E p a f h)).choose_spec (z j)).symm

#print axioms total
#print axioms small
#print axioms first
#print axioms last
#print axioms pre
#print axioms post
end MIPStar.GapFormal.ScalePrice.SumTest
