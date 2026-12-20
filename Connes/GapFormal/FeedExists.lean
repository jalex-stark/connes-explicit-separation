import Connes.GapFormal.FeedKeys

/-! costpacked.tex. Supply the game with coordinate-based controls. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform


set_option maxRecDepth 2048
variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K]

/-- Choose the game data with the coordinate-based control maps (sec:packed). -/
lemma equip (q : Fintype.card F = 2^18) (h : Second.Names K) :
    ∃ w : Front F K, w.d = switches w.e := by
  obtain ⟨r⟩ := First.root q
  obtain ⟨c⟩ := First.checks
  obtain ⟨G⟩ := Design.available (V:=Board F) q Width.board
  let p := Pairing.ofBasis (Module.finBasis F (Board F))
  exact ⟨⟨r,First.frame q,c,switches (First.frame q),G,p,h⟩,rfl⟩

/-- Supply both required finite fields and all data of the packed game (sec:packed). -/
theorem exists_front : ∃ (F K : Type) (_ : Field F) (_ : Fintype F)
    (_ : CharP F 2) (_ : Algebra (ZMod 2) F) (_ : Field K) (_ : Fintype K)
    (w : Front F K), w.d = switches w.e := by
  obtain ⟨T,_,_,h⟩ := Second.available
  letI : Fintype (GaloisField 2 18) := Fintype.ofFinite _
  refine ⟨GaloisField 2 18,T,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,equip ?_ (Classical.choice h)⟩
  rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]

#print axioms equip
#print axioms exists_front
end MIPStar.GapFormal.ScalePrice.Feed
