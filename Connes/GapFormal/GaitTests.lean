import Connes.GapFormal.GaitSpec

/-! costcircuit.tex. Comparing whole blocks including zero pivot positions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Sampler
open Connes.Dinur Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Travel (Scheme)
open Passage (Fiber)
open Finset
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

variable {F Q V : Type} [Field F] [AddCommGroup V] [Module F V]
    (L : Plan F Q V)
variable [CharP F 2] (P : Pairing F V)

/-- Reference reading of a seed block (sec:packing). -/
def tag (i : Fin 3) (z : Q × V) := (L.head i z.1,P.pull (L.piece i) z.2)
/-- Joint reading using the adaptive restriction at a question (sec:packing). -/
def reply (i : Fin 3) (z : Q × V) := (z.1,P.pull (L.cut i z.1) z.2)

/-- Agreement on a full block implies agreement after restriction (sec:packing). -/
lemma restrict {u w : V} (i : Fin 3) (o : Q)
    (h : P.pull (L.piece i) u = P.pull (L.piece i) w) :
    P.pull (L.cut i o) u = P.pull (L.cut i o) w := by
  apply P.injective
  funext k
  have a := congrArg (fun z => P.twist.bit z (L.cut i o k)) h
  simp only [P.pulled,L.subset] at a
  simpa only [P.pulled] using a

/-- The three compatible restricted readings determine the full pullback (sec:packing). -/
lemma together (q : Q) (u w : V)
    (h : ∀ i, P.pull (L.cut i (L.head i q)) u = P.pull (L.piece i) w) :
    P.pull (L.kern q) u = w := by
  apply P.injective
  funext k
  have e (i : Fin 3) :
      P.twist.bit u (L.cut i (L.head i q) k) = P.twist.bit w (L.piece i k) := by
    rw [← P.pulled,h,P.pulled]
  rw [P.pulled,block_sum]
  rw [P.twist.right,P.twist.right,e,e,e]
  rw [← P.twist.right,← P.twist.right,L.split]

variable [DecidableEq V]

/-- All four non-square comparisons in an old orientation use the same padded words
(sec:packing). -/
def scheme : Scheme Q V where
  mark q u k := P.twist.bit u (L.kern q k)
  linear q u := (P.twist.right u).comp (L.kern q).toAddMonoidHom
  test := tag L P
  ref := reply L P
  block i := P.pull (L.piece i)
  bad i u z := decide (P.pull (L.cut i z.1) u ≠ z.2)
  combine z u e := by
    simp only [tag,decide_eq_false_iff_not,not_not] at e
    funext k
    rw [← together L P z.1 u z.2 e,P.pulled,L.project]
  agree i z u h := by
    simp only [reply,decide_eq_false_iff_not,not_not]
    exact restrict L P i z.1 h

/-- Package the adaptive sampler as a fiber with the required phase comparisons (sec:packing). -/
def fiber : Fiber P.twist L.ask (scheme L P) where
  sample := draw L
  factor s k u := by rw [coupling,P.twist.right]; rfl

#print axioms scheme
#print axioms fiber
end MIPStar.GapFormal.ScalePrice.Sampler
