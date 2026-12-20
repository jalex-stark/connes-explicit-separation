import Connes.GapFormal.FirstSymbols

/-! costfirst.tex. Group the bits of each position into nine pairs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)


/-- Array of 153 four-valued cells (sec:intermediate). -/
abbrev Cells := Fin 153 → Fin 4
/-- The seventeen position coordinates including the final scalar (sec:intermediate). -/
abbrev Axis := Option (Fin 16)

/-- Allocate nine cells to each coordinate (sec:intermediate). -/
def slot : Axis × Fin 9 ≃ Fin 153 := Fintype.equivOfCardEq (by
  simp only [Axis,Fintype.card_prod,Fintype.card_option,Fintype.card_fin])

/-- Group the eighteen bits into nine pairs (sec:intermediate). -/
def part : Fin 18 ≃ Fin 9 × Fin 2 := Fintype.equivOfCardEq (by
  simp only [Fintype.card_prod,Fintype.card_fin])

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

/-- Embed the full array into the raw point space (sec:intermediate). -/
def grid (x : Cells) : Wide.V F := fun i => r.sym (x i)
/-- Read the bits for a single position coordinate (sec:intermediate). -/
def bits (x : Cells) (i : Axis) (j : Fin 18) :=
  code (x (slot (i,(part j).1))) (part j).2
/-- Assemble the field value of a coordinate from its bits (sec:intermediate). -/
def fieldAt (x : Cells) (i : Axis) := e.equivFun.symm (bits x i)
/-- Interpret the cell array as an evaluation position (sec:intermediate). -/
def position (x : Cells) : Seed.Domain F := (fun i => fieldAt e x (some i),fieldAt e x none)
/-- Encode a position as an array of paired bits (sec:intermediate). -/
def cellOf (s : Seed.Domain F) : Cells := fun i =>
  code.symm (fun b => e.equivFun (coords s (slot.symm i).1) (part.symm ((slot.symm i).2,b)))

section
omit [Fintype F] [CharP F 2]

/-- Read a coordinate of the decoded position (sec:intermediate). -/
lemma coord (x : Cells) (i : Axis) : coords (position e x) i = fieldAt e x i := by
  cases i <;> rfl

/-- Re-encoding a position preserves its basis coordinates (sec:intermediate). -/
lemma recover_bits (s : Seed.Domain F) (i : Axis) :
    bits (cellOf e s) i = e.equivFun (coords s i) := by
  funext j
  simp only [bits,cellOf,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]

/-- Decoding the cell array recovers the original position (sec:intermediate). -/
lemma recover_position (s : Seed.Domain F) : position e (cellOf e s) = s := by
  have h (i : Axis) : fieldAt e (cellOf e s) i = coords s i := by
    rw [fieldAt,recover_bits,LinearEquiv.symm_apply_apply]
  simp only [position,h,coords]

end

omit [Fintype F] in
/-- Expand a Frobenius conjugate of a position coordinate in the binary basis (sec:intermediate). -/
lemma raised_coord (x : Cells) (i : Axis) (t : Fin 18) :
    frob F t (coords (position e x) i) = ∑ j, frob F t (e j)*↑₂ (bits x i j) := by
  rw [coord,fieldAt,Module.Basis.equivFun_symm_apply,map_sum]
  exact sum_congr rfl fun j _ => by rw [Algebra.smul_def,map_mul,raised,mul_comm]

#print axioms recover_position
#print axioms raised_coord
end MIPStar.GapFormal.ScalePrice.First
