import Connes.GapFormal.JointPrediction
import Connes.GapFormal.TranscriptMean

/-! Dinur/paper/costdirect.tex eq:Efull and eq:twosquare. Use the same
full marginal for the terminal, initial and prefix measurements. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open ScalePrice
local notation "N₂" => BridgeJoin.sq
variable {F A B : Type} [Fintype A] [Fintype B] [DecidableEq ι] [DecidableEq κ]
  (P : Projectors A ι) (Q : Projectors B κ) (u : ι × κ → ℂ)

/-- A single rectangular block has the energy of the joint outcome (eq:Efull). -/
lemma pair_sq (a : A) (b : B) :
    sqF (P.E a*rect u*(flipped Q).E b) = pair u (P.E a) (Q.E b) := by
  rw [flipped,← rect_mul,rect_sq]
  exact BridgeWalsh.proj_sq P Q (a,b) u

/-- The left-oriented matrix mass is the actual vector event mass (eq:Efull). -/
theorem mass_left (b : A → B → Bool) :
    mass P (flipped Q) (rect u) b = event u P Q b := by
  simp only [mass,pair_sq,event]

/-- Transposing the state gives the event with its arguments exchanged (eq:Efull). -/
theorem mass_right (b : B → A → Bool) :
    mass Q (flipped P) (rect u)ᵀ b = event u P Q (fun i j => b j i) := by
  rw [← mass_left,mass,mass,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [← transpose_sq (P.E i*rect u*(flipped Q).E j)]
    simp only [flipped,Matrix.transpose_mul,transpose_transpose,Matrix.mul_assoc]
  · rfl

variable [Fintype F] [DecidableEq F] (f : A → F) (g : B → F)

/-- Identify left full-claim failure with the energy of its mismatch projection (eq:Efull). -/
theorem fail_left (t : B → Bool) :
    mass P (flipped Q) (rect u) (fails t f g) =
      N₂ (Stack.mismatch P Q (fun _ => true) t f g *ᵥ u) := by
  rw [mass_left,Stack.mismatch_event]
  congr 1
  funext i j
  by_cases e : f i = g j
  · simp [Stack.disagree,fails,e]
  · simp [Stack.disagree,fails,e,Ne.symm e]

/-- Identify right full-claim failure using the transposed mismatch (eq:Efull). -/
theorem fail_right (s : A → Bool) :
    mass Q (flipped P) (rect u)ᵀ (fails s g f) =
      N₂ (Stack.mismatch P Q s (fun _ => true) f g *ᵥ u) := by
  rw [mass_right,Stack.mismatch_event]
  congr 1
  funext i j
  simp only [Stack.disagree,fails,Bool.and_true]

#print axioms mass_left
#print axioms mass_right
#print axioms fail_left
#print axioms fail_right
end MIPStar.GapFormal.HS
