import Connes.GapFormal.WiringRaw

/-! costcircuit.tex. Group the quadratic form into 153 inner and 17 outer products. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}


open Power (Tail mon tail)

/-- Choose an ordering for an unordered pair of coordinate indices (sec:packing). -/
lemma ordered (j : Sym2 Axis) : ∃ z : Axis × Axis, Sym2.mk z = j := by
  induction j using Sym2.inductionOn with
  | _ i j => exact ⟨(i,j),rfl⟩

/-- First index of the chosen ordering (sec:packing). -/
def left (j : Sym2 Axis) := (ordered j).choose.1
/-- Second index of the chosen ordering (sec:packing). -/
def right (j : Sym2 Axis) := (ordered j).choose.2

/-- Evaluate the unordered monomial using the chosen pair (sec:packing). -/
lemma mon_eq (x : Axis → F) (j : Sym2 Axis) : mon x j = x (right j) * x (left j) := by
  conv_lhs => rw [← (ordered j).choose_spec]
  rw [mul_comm]
  rfl

/-- Collect terms with a common outer coordinate (sec:packing). -/
def inside (d : Tail Axis F) (x : Axis → F) (i : Axis) :=
  d.1 i + ∑ j : Sym2 Axis, if left j = i then d.2 j * x (right j) else 0

/-- Rewrite the quadratic tail as seventeen outer products (sec:packing). -/
lemma regroup (d : Tail Axis F) (x : Axis → F) :
    tail d x = ∑ i, inside d x i * x i := by
  simp only [tail,Power.linear,inside,add_mul,sum_add_distrib,Finset.sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mon_eq,← mul_assoc]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

#print axioms mon_eq
#print axioms regroup
end MIPStar.GapFormal.ScalePrice.Wiring
