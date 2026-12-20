import Connes.GapFormal.FolioJoint

/-! costfree.tex. Agreement on all character comparisons. -/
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

omit [Fintype V] in
/-- The translation observable is Hermitian in characteristic two (sec:freegame). -/
lemma x_star (k : V) : (x p k)ᴴ = x p k :=
  weyl_star p _ _ ((pairing p).zero_left _)

/-- Overlapping joint and reference outcomes agree on the selected test (sec:freegame). -/
lemma picked {a b : Q × V} (i : Fin 3)
    (h : (jointRead p L).E a * (refRead p L i).E b ≠ 0) :
    (scheme L p).test i a = (scheme L p).ref i b := by
  have t := earlier p L (a:=a) (b:=b) i h
  refine Prod.ext t ?_
  change p.pull (L.piece i) a.2 = p.pull (L.cut i b.1) b.2
  apply p.injective
  funext k
  rw [p.pulled,p.pulled,p.symmetric a.2,p.symmetric b.2]
  have g := sign_x p L.ask L.kern L.stable a (L.piece i k)
  rw [L.localize,t] at g
  have r := sign_x p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s u => L.earlier s i u) b (L.cut i b.1 k)
  rw [L.subset] at r
  exact same_sign (P:=jointRead p L) (Q:=refRead p L i) (a:=a) (b:=b)
    h (x_star p _) g r

/-- Full block masks are projections, as for the three disjoint fields (sec:freegame). -/
def Blocks := ∀ i k, L.piece i (L.piece i k) = L.piece i k

/-- Overlapping full and reference readings agree on the corresponding block (sec:freegame). -/
lemma full (u : Blocks L) {a : V × V} {b : Q × V} (i : Fin 3) {M : Projectors (V × V) (V × V)}
    (h : M.E a * (refRead p L i).E b ≠ 0)
    (w : ∀ k, x p k * M.E a = sgn (p.twist.bit k a.2) • M.E a) :
    (scheme L p).block i a.2 = (scheme L p).block i b.2 := by
  change p.pull (L.piece i) a.2 = p.pull (L.piece i) b.2
  apply p.injective
  funext k
  rw [p.pulled,p.pulled,p.symmetric a.2,p.symmetric b.2]
  have r := sign_x p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s u => L.earlier s i u) b (L.piece i k)
  rw [u i k] at r
  exact same_sign (P:=M) (Q:=refRead p L i) (a:=a) (b:=b)
    h (x_star p _) (w (L.piece i k)) r

#print axioms picked
#print axioms full
end MIPStar.GapFormal.ScalePrice.Bell
