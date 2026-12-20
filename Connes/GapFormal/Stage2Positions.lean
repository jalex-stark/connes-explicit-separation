import Connes.GapFormal.Stage2Names

/-! sec:packed. Address and position spaces and their unconditional letters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Second
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin Finset
open Signal (Draw)
open Incidence (Pairing Plane Design Label)
open Sampler (Plan)
open Tableau (Role Alice Bob AKey BKey countA countB)
open StagePlay (face Answer)
open Power (Address Site Projection Letters)
open scoped Classical Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

/-- Quadratic address space for the ten-bit questions (sec:packed). -/
abbrev X (K : Type) := Address (Fin 2) K K
/-- Quadratic address space with an eight-bit constant term (sec:packed). -/
abbrev Y (K : Type) := Address (Fin 2) K Byte
/-- Evaluation positions of the second quadratic power (sec:packed). -/
abbrev Point (K : Type) := Site (Fin 2) K
variable {K : Type} [Field K] [Fintype K]
variable (h : Names K)

/-- Alice's question word at a quadratic address (sec:packed). -/
def a := Power.word (M:=Fin 2) h.a
/-- Bob's question word at a projected quadratic address (sec:packed). -/
def b := Power.word (M:=Fin 2) h.b

include h in
/-- Alice's address has exactly 100 bits (sec:packed). -/
lemma sizeX : Fintype.card (X K) = 2^100 :=
  Power.short_size (k:=10) h.size h.size

include h in
/-- Bob's address has exactly 98 bits (sec:packed). -/
lemma sizeY : Fintype.card (Y K) = 2^98 :=
  Power.short_size (k:=8) h.size byte_size

include h in
/-- There are two to the thirtieth evaluation positions (sec:packed). -/
lemma sizeP : Fintype.card (Point K) = 2^30 := Power.sites_size h.size

/-- Alice's letters are pairwise independent and uniform (sec:packed). -/
lemma lawA : Letters (U (X K)) (fun t x => a h x t) :=
  Power.allLetters h.a

/-- Bob's projected letters are pairwise independent and uniform (sec:packed). -/
lemma lawB : Letters (U (Y K)) (fun t y => b h y t) :=
  Power.allLetters h.b

#print axioms sizeX
#print axioms sizeY
#print axioms sizeP
#print axioms lawA
#print axioms lawB
end MIPStar.GapFormal.ScalePrice.Second
