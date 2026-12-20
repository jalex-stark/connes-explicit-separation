import Connes.GapFormal.CircuitSymbol

/-! costpacked.tex. Two equations, one cell and no quartic cost for AND. -/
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
variable [CharP F 2] (r : First.Root F)
open First (Root cancel)

omit [CharP F 2] in
/-- The second-bit extractor uses only unary cubic terms (sec:packed). -/
lemma low : Unary (Root.low (F:=F)) :=
  fun i => (Formula.power i 2).add (Formula.entry i)

omit [CharP F 2] in
/-- The first-bit extractor uses only unary cubic terms (sec:packed). -/
lemma high : Unary r.high :=
  fun i => (Formula.entry i).add ((low i).scale r.val)

include r in
/-- With idempotent inputs the two equations already force the legal symbol (sec:packed). -/
lemma Seen.bitMul (h : Seen a f) (k : Seen a g)
    (e : ∀ x, f x ^ 2 = f x) (l : ∀ x, g x ^ 2 = g x) :
    Can a 1 (fun b => Seen b (fun x => f x * g x)) := by
  refine (gate h k (high r) low (fun x => f x + r.val * g x)
    (fun x z => two_bits r _ _ z (e x) (l x))).map ?_
  intro b hb s
  exact ((s.cube.add s.sq).sub ((k.mono hb).scale r.val)).congr
    (fun x => output r _ _ (e x) (l x))

#print axioms Seen.bitMul
end MIPStar.GapFormal.ScalePrice.Circuit
