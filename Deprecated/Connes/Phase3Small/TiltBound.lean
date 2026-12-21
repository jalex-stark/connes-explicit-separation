import Deprecated.Connes.Phase3Small.TiltBoundBase
import Deprecated.Connes.Phase3Small.TiltCompare

/-! Declarations formerly in `Connes.Phase3Small.TiltBound` that no main theorem uses. -/

/-! A conditional left slot can cost 78 × 88 units. Full reports
retain their previous price. -/
namespace MIPStar.Connes.Phase3Small.Beam.Tilted

open Square Matrix
open Duo (Site)
open Double (Test Slot)
open Mask (same_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : Tilt.Paths w r) (f : Fits r)

include q hd t z f

end

open Square Matrix
open Double (Test Slot bitA bitB)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : Tilt.Paths w r) (fit : Fits r)

include q hd t z fit

end

open Square Matrix
open Double (Test Slot)

open Wide (lo)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} (r : w.p.Centers)

end
open Square Matrix

open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
open Aligned (marks_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T (88*δ)} (p : Profile s) (hd : 0 ≤ δ) (t : Mask.Deep w s) (r : w.p.Centers) (paths : Tilt.Paths w r)
  (h : Fits r) (l : Orbit.Transfer (inner p hd r h))

variable (eff : Efficient l)
include t paths eff

end

open Tide (Reading positive amp enough scale)
open Square Crown Weft
open Double (Readout Roles Test Plan)
open Mask (played Strong)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

theorem via_extract (v : Packet w.p (s.board o) T (amp r a C))
    (t' : Strong w (s.board o) T (amp r a C) v.p v.q)
    (e : energy v.rates ≤ 4 * amp r a C ^ 2) (ht : size T = 1)
    (z : w.p.Centers) (paths : Tilt.Paths w z) (h : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    (read : Reading c C) (hc : 858000 ≤ a*C) : Witness (tiny r) := by
  have q : a*C * amp r a C ≤ 1 := by
    rw [mul_comm a C, mul_assoc,Tide.scale r hc]
    exact tiny_one _
  have p := (mul_le_mul_of_nonneg_right hc (positive r hc)).trans q
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨u,hu⟩ := setup (gauge v r₀) ht (by
    linarith only [p,v.pos,Sector.shift_le v r₀ e])
  let y := first v r₀ e u
  have m' : Profile y := profile v r₀ e u hu
  obtain ⟨j,hj⟩ := setup (inner m' v.pos z h) u.norm (by linarith only [p,v.pos])
  obtain ⟨_,_,_,hn,⟨v'⟩⟩ := rest (via_deliver m' v.pos (deep t' r₀ e u) z paths h j hj) j.norm
  exact read v' hn (Tide.scale r hc).le

variable [NeZero N] [NeZero M]

theorem via_sound_frame (z : w.p.Centers) (paths : Tilt.Paths w z) (u : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    (x : Readout N) (y : Readout M) (read : Reading c C) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) (h : ¬ Witness (tiny r)) :
    (played w (s.board o) x y).qValue ≤ 1 - tiny (2*r+b) := by
  apply (played w (s.board o) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin N) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin M) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨v,t,w⟩ := Mask.Entry.capture (T:=T) (P:=P') (Q:=Q') (w:=w) (c:=s.board o)
    (f:=x) (g:=y) (positive r hc) S.corr_isProb
    ((mul_le_mul_of_nonneg_left (sub_le_comm.mp e.le) (by norm_num)).trans (enough r hc hb)) hr
  exact h (via_extract v t w ht z paths u rest read hc)

theorem via_code {e : Relay.Code N M} (z : w.p.Centers) (paths : Tilt.Paths w z) (fit : Fits z)
    (rest : Restores (w:=w) z (s.board o) c a)
    (read : Reading c C) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) (h : ¬ Witness (tiny r))
    (win : (Relay.Code.game w s e o).coValue = 1) :
    Duo.Result (Relay.Code.game w s e o) N M (2*r+b) := by
  have q : (Relay.Code.game w s e o).qValue ≤ 1 - tiny (2*r+b) := by
    change (Relay.Code.game w s e o).toGame.qValue ≤ _
    rw [← (Relay.Code.labels w s e o).q_eq]
    exact via_sound_frame z paths fit rest _ _ read hc hb h
  refine ⟨?_,rfl,rfl,rfl,rfl,Relay.Code.count w s e o,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

end
end MIPStar.Connes.Phase3Small.Beam.Tilted
