import Connes.GapFormal.GridInterpolate

/-! Dinur/paper/costpacked.tex. A cubic row may mix all cells,
but may only use scalar powers of a single cell in each summand. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists
/-- One field element at each record cell (sec:packed). -/
abbrev Record (F : Type) := Cell → F
/-- Four scalar coefficients for each cell's constant through cubic powers (sec:packed). -/
abbrev Coeff (F : Type) := Cell → Fin 4 → F

/-- Sum the cellwise cubic evaluations with their prescribed coefficients (sec:packed). -/
def table (a : Coeff F) (v : Record F) := ∑ i, ∑ k, a i k*v i^k.val

/-- A row is a sum of single-cell polynomials of degree at most three (sec:packed). -/
def Cubic (f : Record F → F) : Prop := ∃ a : Coeff F, ∀ v, table a v = f v

namespace Cubic
variable {f g : Record F → F}

/-- A power through degree three of a single entry is cubic (sec:packed). -/
theorem term (i : Cell) (k : Fin 4) : Cubic (fun v : Record F => v i^k.val) := by
  refine ⟨fun j l => if j = i then if l = k then 1 else 0 else 0,fun v => ?_⟩
  simp [table,ite_mul]

/-- A constant is a cubic row (sec:packed). -/
lemma const (r : F) : Cubic (fun _ => r) := by
  refine ⟨fun j l => if j = 0 then if l = 0 then r else 0 else 0,fun v => ?_⟩
  simp [table,ite_mul]

/-- Reading one record entry is a cubic row (sec:packed). -/
lemma entry (i : Cell) : Cubic (F:=F) (fun v => v i) := by
  simpa using term (F:=F) i 1

/-- Sums of two cubic rows stay cubic (sec:packed). -/
lemma add (a : Cubic f) (b : Cubic g) : Cubic (fun v => f v+g v) := by
  obtain ⟨A,h⟩ := a
  obtain ⟨B,k⟩ := b
  exact ⟨fun i j => A i j+B i j,fun v => by
    simp only [← h,← k,table,add_mul,sum_add_distrib]⟩

/-- Scalar multiplication preserves the cubic row form (sec:packed). -/
lemma scale (r : F) (a : Cubic f) : Cubic (fun v => r*f v) := by
  obtain ⟨A,h⟩ := a
  exact ⟨fun i j => r*A i j,fun v => by simp only [← h,table,mul_assoc,Finset.mul_sum]⟩

/-- A finite sum of cubic rows is cubic (sec:packed). -/
lemma sum {I : Type} [Fintype I] {u : I → Record F → F}
    (h : ∀ i, Cubic (u i)) : Cubic (fun v => ∑ i, u i v) := by
  choose A b using h
  refine ⟨fun i j => ∑ t, A t i j,fun v => ?_⟩
  simp only [← b,table,Finset.sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun t i => ∑ k, A t i k*v i^k.val)]
  exact sum_congr rfl fun i _ => sum_comm

/-- A linear functional of a family of cubic rows is cubic (sec:packed). -/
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
#print axioms Cubic.term
#print axioms Cubic.const
#print axioms Cubic.linear
end MIPStar.GapFormal.ScalePrice.SumTest
