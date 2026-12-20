import Connes.GapFormal.SlotOrdered

/-! costfirst.tex. The extracted view uses the same raw measurement at every visible question. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

open Connes.Dinur Connes.Dinur.Bridge
open BridgeJoin (event event_nn event_le reject sq_nonnegative)
local notation "N₂" => BridgeJoin.sq
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

open BridgeHybrid
variable (d : Control F) (i : Side) (h : High × High) (a : Tape F) (M : Raw F ι)
/-- Extract the line, full and prefix measurements from one physical response family
(sec:intermediate). -/
def staff : Arc.View F ι where
  line t x l := M (lineAt d h a t x l)
  full t p w z := group (M (fullAt d i h a t p w z)) chain
  pref t p w j x := group (M (priorAt d i h a t p w j x)) report

variable (u : ι × κ → ℂ) (P : Projectors (Answer F) ι) (Q : Projectors (Answer F) κ)

/-- Comparing scalar triples is equivalent to comparing the scalars (sec:intermediate). -/
lemma lone (f g : Answer F → F) :
    err u P Q (fun _ => true) (fun _ => true)
      (fun a => singleton (f a)) (fun b => singleton (g b)) =
    event u P Q (fun a b => decide (f a ≠ g b)) := by
  rw [plain]
  congr 1
  funext a b
  exact decide_eq_decide.mpr (not_congr singleton_inj.eq_iff)

/-- Two constant zero summaries have no disagreement (sec:intermediate). -/
lemma void :
    err u P Q (fun _ => true) (fun _ => true)
      (fun _ => (0 : Triple F)) (fun _ => 0) = 0 := by
  simp [plain,event]

#print axioms staff
#print axioms lone
#print axioms void
end MIPStar.GapFormal.ScalePrice.First.Slot
