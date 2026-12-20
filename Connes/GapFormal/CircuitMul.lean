import Connes.GapFormal.CircuitProduct

/-! costcircuit.tex. Four-cell field multiplication. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}
variable [CharP F 2] [Fintype F] (r : First.Root F)

include r in
/-- The raw square root and the second input are shared by the two cubes (sec:packing). -/
lemma Seen.mul (h : Seen a f) (k : Seen a g) :
    Can a 4 (fun b => Seen b (fun x => f x * g x)) := by
  refine (h.root.pair k.store).seq (n:=2) ?_
  rintro b _ ⟨s,t⟩
  have u := (s.seen.add t.seen).store
  have v := (s.seen.add (t.seen.scale r.val)).store
  refine (u.pair v).map ?_
  rintro c l ⟨i,j⟩
  have x := (s.mono l).cube
  have y := (t.mono l).cube
  refine ((((i.cube.sub x).sub y).scale (r.val^2)).sub
    ((j.cube.sub x).sub (y.scale (r.val^3)))).congr fun z => ?_
  rw [product,half_sq]

include r in
/-- Compute a family of field products with four additional cells per product (sec:packing). -/
lemma Seen.products {u v : I → X → F} [Fintype I]
    (h : ∀ i, Seen a (u i)) (k : ∀ i, Seen a (v i)) :
    Can a (Fintype.card I * 4) (fun b => ∀ i, Seen b (fun x => u i x * v i x)) :=
  Can.each (R:=fun i b => Seen b (fun x => u i x * v i x))
    (fun i => (h i).mul r (k i))

#print axioms Seen.mul
#print axioms Seen.products
end MIPStar.GapFormal.ScalePrice.Circuit
