import Connes.Phase3Small.RelayCode
import Deprecated.Connes.Phase3Small.Switched
import Deprecated.Connes.Phase3Small.PeakLift

namespace MIPStar.Connes.Phase3Small.SwitchRow
open Square Crown
open Double (Readout Roles Test Plan)
open Mask (played Strong)
open Mux (Meter)
open Weighted (amplitude bits budget reserve scale positive enough)
noncomputable section
variable {d k r b n m l t : ℕ} {T : Rect d k} {w : Mask} {c : Test}
    {v : Roles} {o : Weft.Play n m} {p : Plan n m} {s : Relay n m}



theorem extract (v : Packet w.p (s.board o) T (amplitude .eight r b))
    (t : Strong w (s.board o) T (amplitude .eight r b) v.p v.q)
    (e : energy v.rates ≤ 4 * amplitude .eight r b ^ 2) (ht : size T = 1)
    (z : w.p.Centers) (paths : w.Paths z) (h : Fits z) (a : Relay.Valid s w o) (f : Weft.Forces o b) :
    Witness (tiny r) := by
  have p : 2^(reserve .eight) * tiny (budget .eight r b) ≤ tiny (r+(b+13)) := tiny_mul le_rfl
  have q := p.trans (tiny_one _)
  obtain ⟨r₀⟩ := Sector.peak v.rates
  obtain ⟨u⟩ := transfer_exists (Sector.gauge v r₀) ht (by
    apply (mul_le_mul_of_nonneg_left (Sector.shift_le v r₀ e) (by norm_num)).trans
    simp only [amplitude,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num [scale,reserve]) (tiny_pos _).le).trans q)
  let y := Sector.first v r₀ e u
  obtain ⟨j⟩ := transfer_exists (gauge y z h) u.norm (by
    simp only [amplitude,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num [scale,reserve]) (tiny_pos _).le).trans q)
  apply f (Relay.trial (deliver (Sector.deep t r₀ e u) z paths h j) a) j.norm
  simp only [amplitude,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (by norm_num [scale,reserve]) (tiny_pos _).le).trans p

variable [NeZero l] [NeZero t]

theorem sound_frame (z : w.p.Centers) (paths : w.Paths z) (u : Fits z) (a : Relay.Valid s w o)
    (x : Readout l) (y : Readout t) (f : Weft.Forces o b) (h : ¬ Witness (tiny r)) :
    (played w (s.board o) x y).qValue ≤ 1 - tiny (bits .eight r b) := by
  apply (played w (s.board o) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin l) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin t) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨v,t,w⟩ := Mask.Entry.capture (T:=T) (P:=P') (Q:=Q') (w:=w) (c:=s.board o)
    (f:=x) (g:=y) (positive .eight r b) S.corr_isProb
    ((mul_le_mul_of_nonneg_left (sub_le_comm.mp e.le) (by norm_num)).trans (enough .eight r b)) hr
  exact h (extract v t w ht z paths u a f)

theorem code {e : Relay.Code l t} (z : w.p.Centers) (paths : w.Paths z) (fit : Fits z) (a : Relay.Valid s w o)
    (f : Weft.Forces o b) (h : ¬ Witness (tiny r))
    (win : (Relay.Code.game w s e o).coValue = 1) :
    Duo.Result (Relay.Code.game w s e o) l t (bits .eight r b) := by
  have q : (Relay.Code.game w s e o).qValue ≤ 1 - tiny (bits .eight r b) := by
    change (Relay.Code.game w s e o).toGame.qValue ≤ _
    rw [← (Relay.Code.labels w s e o).q_eq]
    exact sound_frame z paths fit a _ _ f h
  refine ⟨?_,rfl,rfl,rfl,rfl,Relay.Code.count w s e o,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

#print axioms extract
#print axioms code
end
end MIPStar.Connes.Phase3Small.SwitchRow
