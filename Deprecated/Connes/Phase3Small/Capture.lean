import Connes.Phase3Small.Capture
import Deprecated.Connes.Phase3Small.FastLift
import Deprecated.Connes.Phase3Gap.Parity

/-! Declarations formerly in `Connes.Phase3Small.Capture` that no main theorem uses. -/

/-! Use one miss probability for the two directions of a failed sign
comparison, while retaining the individual rectangle bounds needed to
lift every rejected pair of inner events. -/
namespace MIPStar.Connes.Phase3Small
open Square AltPort Crown Finset
open Double (Readout Test Reply bitA bitB)
open Frame (played check)
open Mux (Meter coarse_sq)
open Nine (twice read_pull)
noncomputable section
variable {d k r l t : ℕ} {T : Rect d k} {w : Frame} {c : Test} {δ : ℝ}

variable {f : Readout l} {g : Readout t} {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
  {corr : Corr J J (Fin l) (Fin t)}

theorem capture (hc : corr.IsProb) (hs : 1 - (played w c f g).winProb corr ≤ tiny (r*2+4))
    (hr : ∀ x y u v, size ((P x).P u*T*(Q y).P v)^2 = corr x y u v) :
    Nonempty (Packet w c T (tiny r)) := by
  refine ⟨⟨⟨fun x => (P x).post (f x),fun j => (Q j).post (g j),(tiny_pos _).le,?_⟩,?_⟩⟩
  · intro A B _ _ _ _ x j F G u v h
    apply to_amplitude (w:=4) (rectHSNorm_nonneg _ _)
    rw [twice,twice,coarse_sq]
    apply le_trans _ (miss hc hs x j)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [hr]
    split
    · rename_i t
      have e : (played w c f g).V x j a b = false := h _ _ t.1 t.2
      rw [e,if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  intro i j b
  simp only [twice]
  refine Phase3Gap.parity_close _ _ _ _ _ b (hr i j) ?_ (miss hc hs i j)
  intro a b hv
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1

namespace Packet
variable (s : Packet w c T δ)

end Packet
#print axioms capture
end
end MIPStar.Connes.Phase3Small
