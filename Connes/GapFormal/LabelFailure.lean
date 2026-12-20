import Connes.GapFormal.MatrixEvent

/-! Dinur/paper/costreuse.tex. Failure projections for successful
decoder readouts on either side. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Decoder
variable {F A B X Y ι κ Z : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (P : Projectors A ι) (Q : Projectors B κ)
  (s : A → Bool) (t : B → Bool) (u : ι × κ → ℂ)


/-- Select all unsuccessful outcomes of a local measurement (sec:reuse). -/
def failure := BridgeWalsh.select P (fun a => !(s a))
/-- Place the failure event on the left tensor factor (sec:reuse). -/
def failL := failure P s ⊗ₖ (1 : Op κ)
/-- Place the failure event on the right tensor factor (sec:reuse). -/
def failR := (1 : Op ι) ⊗ₖ failure Q t

/-- Left failure is an orthogonal projection (sec:reuse). -/
lemma left_orth : Orth (failL (κ:=κ) P s) :=
  Orth.tensor (HS.choose_orth _ _) Orth.identity

/-- Right failure is an orthogonal projection (sec:reuse). -/
lemma right_orth : Orth (failR (ι:=ι) Q t) :=
  Orth.identity.tensor (HS.choose_orth _ _)

/-- The left failure energy is its marginal event mass (sec:reuse). -/
theorem left_event :
    N₂ (failL P s *ᵥ u) = event u P Q (fun a _ => !(s a)) := by
  rw [(left_orth P s).energy]
  change pair u (failure P s) 1 = _
  rw [← Q.sum,failure,BridgeWalsh.select,pair_sum_l,event]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_sum_r]
  refine sum_congr rfl fun j _ => ?_
  split
  · rfl
  · simp [pair]

/-- The right failure energy is its marginal event mass (sec:reuse). -/
theorem right_event :
    N₂ (failR Q t *ᵥ u) = event u P Q (fun _ b => !(t b)) := by
  rw [(right_orth Q t).energy]
  change pair u 1 (failure Q t) = _
  rw [← P.sum,pair_sum_l,event]
  refine sum_congr rfl fun i _ => ?_
  rw [failure,BridgeWalsh.select,pair_sum_r]
  refine sum_congr rfl fun j _ => ?_
  split
  · rfl
  · simp [pair]

/-- Reversing the order of the tensor factors negates no amplitudes (sec:reuse). -/
def reverse (u : ι × κ → ℂ) (i : κ × ι) := u (i.2,i.1)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Swapping tensor coordinates preserves vector energy (sec:reuse). -/
lemma reversed : N₂ (reverse u) = N₂ u :=
  (HS.rect_sq (reverse u)).symm.trans ((HS.transpose_sq (HS.rect u)).trans (HS.rect_sq u))

/-- Swapping the state and both readouts preserves the corresponding event mass (sec:reuse). -/
theorem reversed_event (r : A → B → Bool) :
    event (reverse u) Q P (fun j i => r i j) = event u P Q r := by
  rw [← HS.mass_left]
  exact HS.mass_right P Q u (fun j i => r i j)

end Decoder
#print axioms Decoder.left_event
#print axioms Decoder.right_event
#print axioms Decoder.reversed_event
end MIPStar.GapFormal.ScalePrice
