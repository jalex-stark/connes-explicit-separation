import Connes.GapFormal.Inspection
import Connes.GapFormal.Tables
import Connes.Dinur.BridgePath.Family

/-! Dinur/paper/schedules.tex. Keep answer types abstract across steps.
This avoids reducing any of the huge finite cardinalities inside a later proof. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.BridgeJoin Connes.Dinur.BridgePath
open scoped Classical
set_option maxHeartbeats 1200000

/-- A uniform comparison game ready for another closed or terminal trial (sec:schedules). -/
def Stage (m : ℕ) (v : ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nonempty A) (_ : Nonempty B)
    (V : Bits m → Bits m → A → B → Bool),
    Comparison (freeGame V) ∧ Mirrors V ∧ (freeGame V).qValue ≤ v

/-- Uniform finite description, without any comparison requirement at the last step
(sec:schedules). -/
def Bound (m : ℕ) (v : ℝ) : Prop :=
  ∃ C : CGame, C.nX = 2^m ∧ C.nY = 2^m ∧ (∀ x y, C.toGame.w x y = 1) ∧
    C.coValue = 1 ∧ C.qValue ≤ v

/-- Turn the actual finite and commuting play on the affine indices into a CGame (sec:schedules). -/
theorem finish {m : ℕ} {v : ℝ} {A B : Type} [Fintype A] [Fintype B]
    (V : Bits m → Bits m → A → B → Bool) (h : Mirrors V) (hq : (freeGame V).qValue ≤ v) :
    Bound m v := by
  let c := (Fintype.card (Bits m) : ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨C,hx,hy,_,_,hw,hco,hqa⟩ := uniform_description (freeGame V)
    (mul_pos hc hc) (fun _ _ => rfl)
  exact ⟨C,hx.trans (bits_card _),hy.trans (bits_card _),hw,hco.trans
    (Mirrors.co_one _ h ((free_total V).trans_ne one_ne_zero)),hqa.le.trans hq⟩

/-- An intermediate game also supplies an independently checkable finite table (sec:schedules). -/
theorem Stage.bound {m : ℕ} {v : ℝ} (h : Stage m v) : Bound m v := by
  obtain ⟨A,B,_,_,_,_,V,_,hm,hq⟩ := h
  exact finish V hm hq

#print axioms finish
#print axioms Stage.bound
end MIPStar.GapFormal
