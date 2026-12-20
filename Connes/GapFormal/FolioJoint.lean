import Connes.GapFormal.FolioOverlap

/-! costfree.tex. The joint and reference measurements and their question fields. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Bell
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (p : Pairing F V)

open Sampler (Plan scheme)
variable {Q : Type} [Fintype Q] [DecidableEq Q] (L : Plan F Q V)

/-- Coarse computational question and the character of its kernel (sec:freegame). -/
def jointRead := controlled p L.ask L.kern L.stable

/-- Preceding questions and the full character of a single block (sec:freegame). -/
def refRead (i : Fin 3) :=
  controlled p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s k => L.earlier s i k)

/-- Overlap with a seed measurement determines the joint question (sec:freegame). -/
lemma read_joint {a : Q × V} {b : V × V} {P : Projectors (V × V) (V × V)}
    (h : (jointRead p L).E a * P.E b ≠ 0)
    (e : ∀ k, z p k * P.E b = sgn (p.twist.bit k b.1) • P.E b) :
    a.1 = L.ask b.1 :=
  overlap L.ask (M:=jointRead p L) (N:=P) (a:=a) (b:=b) h
    (selected p L.ask L.kern L.stable a) (read_seed p L.ask (P.E b) b.1 e)

/-- The first joint question agrees with the opposite data seed (sec:freegame). -/
lemma dataA {a : Q × V} {b : V × V}
    (h : (jointRead p L).E a * (west p).measure.E b ≠ 0) :
    a.1 = L.ask b.1 :=
  read_joint p L (P:=(west p).measure) (a:=a) (b:=b) h (fun k => (west p).fst k b)

/-- The second joint question agrees with the opposite data seed (sec:freegame). -/
lemma dataB {a : V × V} {b : Q × V}
    (h : (top p).measure.E a * (jointRead p L).E b ≠ 0) :
    b.1 = L.ask a.1 :=
  read_joint p L (P:=(top p).measure) (a:=b) (b:=a)
    (reflected (M:=(top p).measure) (N:=jointRead p L) (a:=a) (b:=b) h)
    (fun k => (top p).fst k a)

/-- Each earlier question agrees with its reference prefix (sec:freegame). -/
lemma earlier {a b : Q × V} (i : Fin 3)
    (h : (jointRead p L).E a * (refRead p L i).E b ≠ 0) :
    L.head i a.1 = b.1 := by
  refine overlap (fun s => L.head i (L.ask s))
    (M:=jointRead p L) (N:=refRead p L i) (a:=a) (b:=b) h ?_
    (selected p _ _ _ b)
  have w : band L.ask a.1 * (jointRead p L).E a = (jointRead p L).E a :=
    selected p L.ask L.kern L.stable a
  conv_lhs => rhs; rw [← w]
  rw [← Matrix.mul_assoc,band_restrict,w]

#print axioms dataA
#print axioms dataB
#print axioms earlier
end MIPStar.GapFormal.ScalePrice.Bell
