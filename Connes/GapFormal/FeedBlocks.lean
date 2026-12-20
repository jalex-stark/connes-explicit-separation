import Connes.GapFormal.FeedAccess

/-! costfree.tex. Adaptive dependence on the preceding outputs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F]
    {A B C X Y Z : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
variable (a : Access F A X) (b : X → Access F B Y) (c : X → Y → Access F C Z)
local notation "S₁" => A × B × C
local notation "Q₁" => X × Y × Z

/-- Keep only the outputs preceding the specified block (sec:freegame). -/
def firsts (i : Fin 3) (q : Q₁) : Q₁ :=
  match i with
  | 0 => 0
  | 1 => (q.1,0,0)
  | 2 => (q.1,q.2.1,0)

/-- Projection onto a single block of the three-block seed (sec:freegame). -/
def chunk (F A B C : Type) [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C] (i : Fin 3) :
    (A × B × C) →ₗ[F] (A × B × C) :=
  match i with
  | 0 => LinearMap.id.prodMap 0
  | 1 => LinearMap.prodMap 0 (LinearMap.id.prodMap 0)
  | 2 => LinearMap.prodMap 0 (LinearMap.prodMap 0 LinearMap.id)

/-- Read the three outputs in order adapting to the preceding values (sec:freegame). -/
def visit (s : S₁) : Q₁ :=
  let x := a.get s.1
  let y := (b x).get s.2.1
  (x,y,(c x y).get s.2.2)

/-- Choose a preimage using the three successive sections (sec:freegame). -/
def back (q : Q₁) : S₁ := (a.put q.1,(b q.1).put q.2.1,(c q.1 q.2.1).put q.2.2)

/-- Product of the three kernel projections at a given output (sec:freegame). -/
def kernel (q : Q₁) : (S₁) →ₗ[F] (S₁) :=
  a.ker.prodMap ((b q.1).ker.prodMap (c q.1 q.2.1).ker)

/-- The adaptive prediction is constant along its selected kernel (sec:freegame). -/
lemma stable (s k : S₁) :
    visit a b c (s + kernel a b c (visit a b c s) k) = visit a b c s := by
  simp only [visit,kernel,LinearMap.prodMap_apply,Prod.fst_add,Prod.snd_add,Access.stable]

/-- Truncation of the observed word retains exactly the preceding blocks (sec:freegame). -/
lemma earlier (s k : S₁) (i : Fin 3) :
    firsts i (visit a b c (s + chunk F A B C i k)) = firsts i (visit a b c s) := by
  fin_cases i <;>
    simp [firsts,visit,chunk]

#print axioms stable
#print axioms earlier
end MIPStar.GapFormal.ScalePrice.Feed
