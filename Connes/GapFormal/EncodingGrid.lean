import Connes.GapFormal.EncodingSummary

/-! costpacked.tex. Identify every test in the full power before exceptions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed
open First hiding Record
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

open Lists (Row Rows Cell cells)
open Second (Point)
open SumTest (Record Cubic)
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable (x : Second.X K) (y : Second.Y K)

/-- Alice's role on a given grid point (sec:packed). -/
def left (t : Point K) : AKey := (Second.a w.h x t).1
/-- Bob's role on a given grid point (sec:packed). -/
def right (t : Point K) : BKey := (Second.b w.h y t).1

/-- Both local role arrays fit their budgets (sec:packed). -/
def active : Prop := Within (left w x) ∧ Within (right w y)

/-- The full power accepts exactly when all pointwise tests agree (sec:packed). -/
lemma full_iff (u v : Book F K) :
    w.complete.V x y u v = true ↔
      ∀ t, test w (left w x t) (right w y t) (u t) (v t) = false := by
  simp only [Front.complete,Second.full,Power.powered,Power.game,
    Connes.Dinur.BridgeJoin.freeGame,decide_eq_true_eq]
  apply forall_congr'
  intro t
  exact Iff.of_eq (Bool.not_eq_true' (test w (left w x t) (right w y t) (u t) (v t)))

/-- Use the full verifier on active pairs and accept the exceptional pairs (sec:packed). -/
lemma packed_eq (u v : Book F K) :
    w.packed.V x y u v = if active w x y then w.complete.V x y u v else true := by
  change (if Second.fitsA w.h x ∧ Second.fitsB w.h y then w.complete.V x y u v else true) = _
  by_cases h : active w x y
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

include w in
/-- The complete array of comparison coordinates fits one record (sec:packed). -/
lemma capacity : Fintype.card (Point K × Lane) ≤ cells := by
  have e : Fintype.card Lane = 3600*65536 := Fintype.card_fin _
  rw [Fintype.card_prod,Second.sizeP w.h,e]
  decide

#print axioms full_iff
#print axioms packed_eq
#print axioms capacity
end MIPStar.GapFormal.ScalePrice.Encoding
