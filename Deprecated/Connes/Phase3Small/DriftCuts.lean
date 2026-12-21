import Connes.Phase3Small.DriftCuts
import Deprecated.Connes.Phase3Small.TideGames
import Deprecated.Connes.Phase3Gap.TightForces
import Deprecated.Connes.Phase3Weft.Scoring

/-! Declarations formerly in `Connes.Phase3Small.DriftCuts` that no main theorem uses. -/

/-! The relay comparisons expensive enough to affect the final budget
use at most two left labels. Group all rejected right replies for each
such label before estimating it. -/
namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort
open Mux (coarse_sq Meter)
variable {n m l t d k : ℕ} {w : Mask} (r : w.p.Centers)
    (s : Relay l t) (o : Play l t)

instance : Decidable (Checked (w:=w) r s o) := by
  unfold Checked; infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 32768 in
theorem quill : Checked (w:=Quill.mask) Quill.centers Quill.sheet QuillPayload.board := by
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 32768 in
theorem lark : Checked (w:=Lark.mask) Lark.centers Lark.sheet LarkPayload.board := by
  decide +kernel

noncomputable section
variable {r s o} {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board o) T δ)
    (h : s.Valid w o) (paid : Coast.Paid (w:=w) r s o 600000)
    (chk : Checked (w:=w) r s o)

include h
theorem bound (x : Fin l) (y : Fin t) (e : y ∈ o.choices x) (v : I) :
    let f := s.row x y
    let g := ban (o.check x y) f v
    size (((D.a (s.p.x x)).post f).P v*T*((D.b (s.p.y y)).post g).P true) ≤
      (Coast.cost (w:=w) r s x y : ℝ)/10*δ := by
  let f := s.row x y
  let g := ban (o.check x y) f v
  let B := D.b (s.p.y y)
  obtain ⟨k,_,q⟩ := h x y e
  have l : size (((D.a (s.p.pass x y)).post f).P v*T*(B.post g).P true) ≤
      (Coast.hitCost (w:=w) r (s.p.pass x y) (s.p.y y) : ℝ)/10*δ := by
    apply D.hit _ _ k
    intro i j hi hj
    obtain ⟨a,ha,ea⟩ := of_decide_eq_true hj
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (ea.symm.trans (q a j i (hi.trans ha.symm) t))
  have p := (Coast.agree D h x y e v).rproj ((B.post g).proj true)
  apply p.bound.trans
  unfold Coast.cost
  push_cast
  linarith only [l]

end
end MIPStar.Connes.Phase3Small.Drift
