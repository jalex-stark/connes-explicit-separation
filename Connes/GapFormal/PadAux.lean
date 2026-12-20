import Connes.GapFormal.PadPredict
import Mathlib.FieldTheory.Finite.GaloisField

/-! costfirst.tex. Existence of internal indices by cardinality. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Wide
open Grove Grove.Bill Grove.Raw HS Wire Real Channel Leakage
variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
local notation "Par" => (Draw.uniform F)
local notation "All" => (Draw.uniform (Point E))


set_option exponentiation.threshold 512
/-- Unused coordinates completing the padded point space (sec:intermediate). -/
abbrev Extra (F : Type) := Fin 171 → F

omit [Field E] in
/-- Construct the internal chart and alphabet injections by cardinality (sec:intermediate). -/
theorem chart (s : Fintype.card E = (Fintype.card F)^18) :
    Nonempty (Chart F E (Extra F)) := by
  have p : 0 < Fintype.card F := Fintype.card_pos
  have z : Fintype.card (Point E) = (Fintype.card F)^324 := by
    simp only [Point,Fintype.card_fun,Fintype.card_fin,s,← pow_mul]
  have i : Fintype.card (Point E) = Fintype.card (V F × Extra F) := by
    rw [z]
    simp only [V,Extra,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Lines F × F) ≤ Fintype.card (Line E) from by
      rw [show Fintype.card (Line E) = _ from z]
      simp only [Lines,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
      rw [← pow_succ]
      exact Nat.pow_le_pow_right p (by decide))
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card F ≤ Fintype.card E from by
      rw [s]; exact Nat.le_self_pow (by decide) _)
  exact ⟨Fintype.equivOfCardEq i,a,b⟩

/-- Auxiliary fields exist without fixing a basis in the player interfaces (sec:intermediate). -/
theorem auxiliary : ∃ (K : Type) (_ : Field K) (h : Fintype K), @Fintype.card K h = 2^324 := by
  letI : Fintype (GaloisField 2 324) := Fintype.ofFinite _
  exact ⟨GaloisField 2 324,inferInstance,inferInstance,by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]⟩

#print axioms chart
#print axioms auxiliary
end MIPStar.GapFormal.ScalePrice.Wide
