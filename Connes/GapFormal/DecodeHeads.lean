import Connes.GapFormal.DecodeNumerical

/-! costrank.tex. The first point rank is the mode probability. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (ρ : Reports F)


/-- The first padded rank is the maximum probability (sec:directions). -/
lemma padded_top [Nontrivial A] (B : Type) [Fintype B] [Nontrivial B] (p : Draw A) :
    down (left B p.w) (one (A ⊕ B)) = top p := by
  apply le_antisymm
  · unfold down
    cases order (left B p.w) (one (A ⊕ B)) with
    | inl i => exact peak p.w i
    | inr _ => exact p.pos _
  exact peak (left B p.w) (Sum.inl (champion p.w))

/-- The first point rank equals mean agreement with its selected mode (sec:directions). -/
lemma point_head (x : Point F) :
    U ρ x (one (Alphabet F)) = (Par).E (fun s => (nearby ρ x s).w (mode ρ x)) := by
  rw [U,padded_top]
  rfl

/-- Express the average first point rank by the modal probabilities along lines (sec:directions). -/
lemma agree_mean : meanV (Pts) (U ρ) (one (Alphabet F)) =
    (Lns).E (fun w => home (Par) readAt (mode ρ ∘ run w) (ρ w)) := by
  have k := incident (fun x w => (localLaw ρ w (x 0)).w (mode ρ x))
  simp only [param] at k
  simp only [meanV,point_head]
  exact k

/-- Compute the difference of first ranks in terms of gap and signed hits (sec:directions). -/
lemma head_diff : 2*(Z ρ (one (Alphabet F))-meanV (Pts) (U ρ) (one (Alphabet F))) =
    spread (Z ρ)-(Lns).E (ws ρ) := by
  rw [agree_mean]
  unfold ws signedHit
  rw [Draw.add,Draw.sub,Draw.const,Draw.scale]
  change _ = _ - (_+(Lns).E fun w => rest (R ρ w))
  rw [← rest_mean]
  change _ = _ - (_+rest (Z ρ))
  unfold rest spread
  ring

#print axioms head_diff
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
