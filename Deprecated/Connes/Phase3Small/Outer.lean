import Connes.Phase3Small.Outer
import Deprecated.Connes.ShardRules
import Deprecated.Connes.SquarePrecision
import Deprecated.Connes.DuoEncode
import Deprecated.Connes.DuoData
import Deprecated.Connes.Sync.Raw
import Deprecated.Connes.TritAnswer
import Deprecated.Connes.WideStripe
import Deprecated.Connes.Sail.Lift
import Deprecated.Connes.Narrow.Program
import Deprecated.Connes.Arch.Program
import Deprecated.Connes.MuxMain
import Deprecated.Connes.Binary.Main

/-! Declarations formerly in `Connes.Phase3Small.Outer` that no main theorem uses. -/

/-! Every pair of coarse reports forcing a rejection
has a small joint amplitude. Use this first on the outer questions. -/
namespace MIPStar.Connes.Phase3Small
open Square AltPort Finset Crown
open Double (Readout Test Reply Lift)
open Frame (played total check)
open Mux (coarse_sq)
open Nine (twice)
open Mux (Meter)
noncomputable section
variable {d k r l t : ℕ} {T : Rect d k} {c : Test} {w : Frame}

variable {f : Readout l} {g : Readout t} {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
    {corr : Corr J J (Fin l) (Fin t)}

theorem miss (hc : corr.IsProb) (hs : 1 - (played w c f g).winProb corr ≤ tiny (r*2+4))
    (x j : J) : missProb (played w c f g) corr x j ≤ 2^4 * tiny (r*2+4) := by
  have hp : 0 < (played w c f g).total := by rw [total]; norm_num
  have h := at_le (fun i j => mul_nonneg ((played w c f g).μ_nonneg i j)
    (miss_nonneg (G:=played w c f g) hc i j)) x j
  rw [all_misses hp.ne' hc,Game.μ,show (played w c f g).w x j = 1 from rfl,
    div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at h
  apply h.trans
  rw [mul_comm,total]
  exact mul_le_mul (by norm_num) hs
    (sub_nonneg.mpr ((played w c f g).winProb_le_one hc)) (by positivity)

theorem decode (hc : corr.IsProb) (hs : 1 - (played w c f g).winProb corr ≤ tiny (r*2+4))
    (hr : ∀ x y u v, size ((P x).P u*T*(Q y).P v)^2 = corr x y u v) :
    Nonempty (Raw w c T (tiny r)) := by
  refine ⟨⟨fun x => (P x).post (f x),fun j => (Q j).post (g j),(tiny_pos _).le,?_⟩⟩
  intro A B _ _ _ _ x j F G u v h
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

namespace Raw
variable {δ : ℝ} (s : Raw w c T δ)

end Raw
end
end MIPStar.Connes.Phase3Small

/-! The first lift transports any pair of inner events.
The inner tests at this stage apply only along outer edges. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Test Reply Letter Lift)
open Frame (check test)
open Duo (Site edge)
open Mux (Meter)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}

namespace Raw
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Raw w c T δ) (r : Lift s.magic)

def middle : Middle w c r.state (29446*δ) where
  p u := r.left u ((s.p u.1).post Prod.snd)
  q v := r.right v ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Lift.left,Lift.right,read_pull,read_pull]
    apply le_trans _ (show 920*(32*δ) + 6*δ ≤ 29446*δ by linarith)
    apply r.send u v h _ _ a b s.pos
    rw [twice,twice]
    exact s.preimage u.1 v.1 u.2 v.2 f g a b z

end Raw
end
end MIPStar.Connes.Phase3Small
