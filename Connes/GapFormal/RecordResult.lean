import Connes.GapFormal.IndependentRows

/-! Dinur/paper/costpacked.tex and costscaleprice.tex. The full result
once the cubic game and local decoder are supplied over the same field. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]

variable [CharP F 2] [Nonempty X] (g : Source X Y I J F)

include g in
/-- sec:scaleprice. Choose the information set and capacity injection for the cubic source. -/
theorem from_source_trial (n : Sizes X Y F) (s : Fin 18 ↪ F) (b : Bundle F)
    (h : b.Recovers s) :
    HasTrial := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 15) ≤ Fintype.card F by rw [n.field,Fintype.card_fin]; decide)
  obtain ⟨p,hp⟩ := capacity s E n.field
  exact g.finish_trial s E p b n hp h

end MIPStar.GapFormal.ScalePrice.Codes
