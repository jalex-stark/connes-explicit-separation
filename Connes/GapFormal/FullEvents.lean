import Connes.GapFormal.StageTransfer

/-! Dinur/paper/costdirect.tex eq:Efull. Resolve the actual joint law
of the successful decoder and full transcript on the full vector. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {L G A : Type} [Fintype L] [Fintype G] [Fintype A]
  [DecidableEq ι] [DecidableEq κ]
  (D : Projectors L κ) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Joint mass of a predicate at the full prompt (eq:Efull). -/
def mass (b : L → G → Bool) :=
  ∑ l, ∑ w, if b l w then sqF (D.E l*Y*K.E w) else 0

/-- Each joint decoder and transcript event has nonnegative mass (eq:Efull). -/
theorem mass_nn (b : L → G → Bool) : 0 ≤ mass D K Y b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact sqF_nn _
    · exact le_rfl

/-- Increasing an event increases its measured mass (eq:Efull). -/
lemma mass_le {b c : L → G → Bool} (h : ∀ l w, b l w → c l w) :
    mass D K Y b ≤ mass D K Y c := by
  refine sum_le_sum fun l _ => sum_le_sum fun w _ => ?_
  split
  · rename_i hb
    rw [if_pos (h l w hb)]
  · split
    · exact sqF_nn _
    · exact le_rfl

/-- Coarse transcript readout computes the fine joint event mass (eq:Efull). -/
theorem frame_event [DecidableEq A] (a : L → A) (b : A → G → Bool) :
    frame (coarse D a) Y (fun j => BridgeWalsh.select K (b j)) =
    mass D K Y (fun l => b (a l)) := by
  unfold frame
  simp only [Matrix.mul_assoc]
  rw [group_array D a (fun j => Y*BridgeWalsh.select K (b j))]
  simp only [← Matrix.mul_assoc,resolve_selected,mass]

/-- Thinking of a correction as a Boolean edge on a string of discrepancies avoids imposing any
independence across stages (eq:Efull). -/
def fails {F : Type} [DecidableEq F] (ok : G → Bool) (w : L → F) (y : G → F)
    (l : L) (u : G) := ok u && decide (y u ≠ w l)

/-- A successful decoder disagrees with the incoming claim and agrees with the next claim
(eq:Efull). -/
def fixes {F : Type} [DecidableEq F] (ok : G → Bool) (w w' : L → F)
    (y y' : G → F) (l : L) (u : G) := fails ok w y l u && decide (y' u = w' l)

/-- Identify the measured frame with the event of correcting an incorrect claim (eq:Efull). -/
theorem fixes_event {F B : Type} [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]
    (ok : G → Bool) (a : L → (F × F) × B) (y y' : G → F) :
    frame (coarse D a) Y (fun j => BridgeWalsh.select K
      (fun u => (ok u && decide (y u ≠ j.1.1)) && decide (y' u = j.1.2))) =
    mass D K Y (fixes ok (fun l => (a l).1.1) (fun l => (a l).1.2) y y') :=
  frame_event D K Y a _

#print axioms mass_nn
#print axioms frame_event
#print axioms fixes_event
end MIPStar.GapFormal.HS
