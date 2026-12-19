import Connes.Phase3Wing.RayFirst
import Connes.Phase3Gap.PointTransport

/-! Start all existing second stages at a reduced price. -/
namespace MIPStar.Connes.Phase3Wing.Ray
open Phase3Small Square Crown Weft
open Phase3Small.Tide (positive amp enough)
open Double (Readout Roles Test Plan)
open Phase3Small.Mask (played)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a a₀ : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

def Offer (w : Mask) (q : Double.Test) (c : Board n m) (a : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {δ : ℝ} {v : Aligned w.p q T (88*δ)},
    Beam.Profile v → 0 ≤ δ → Mask.Deep w v → size T = 1 → 858000*δ ≤ 1 →
      ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (a*δ))

theorem lift {δ : ℝ} (D : Pack w (s.board o) T δ)
    (offer : Offer w (s.board o) c a₀) (scale : a₀*(72/100)=a)
    (ht : size T = 1) (he : 858000*δ ≤ 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (a*δ)) := by
  obtain ⟨p⟩ := Sector.peak D.s.rates
  have e : energy D.s.rates ≤ 4*δ^2 := by linarith only [D.cost,D.sp,sq_nonneg D.β]
  obtain ⟨j⟩ := transfer_exists (Beam.gauge D.s p) p (Lantern.fine _ _) ht (by
    linarith only [he,D.s.pos,Sector.shift_le D.s p e])
  have hl : 0 ≤ 72/100*δ := mul_nonneg (by norm_num) D.s.pos
  obtain ⟨x,y,z,hz,⟨t⟩⟩ := offer (D.profile p j) hl (D.deep p j) j.norm
    (by linarith only [he,D.s.pos])
  rw [← mul_assoc,scale] at t
  exact ⟨x,y,z,hz,⟨t⟩⟩

variable [NeZero N] [NeZero M]

theorem sound_frame (offer : Offer w (s.board o) c a₀) (scale : a₀*(72/100)=a)
    (x : Readout N) (y : Readout M) (read : Phase3Gap.Point.Reading c C) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    (played w (s.board o) x y).qValue ≤ 1 - tiny (2*r+b) := by
  apply (played w (s.board o) x y).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,hr⟩ := Mux.asymmetric S
  let P' : J → Meter (Fin N) d := fun x => ⟨P x,hp x⟩
  let Q' : J → Meter (Fin M) k := fun y => ⟨Q y,hq y⟩
  obtain ⟨D⟩ := Lantern.capture (T:=T) (P:=P') (Q:=Q') (w:=w) (c:=s.board o)
    (f:=x) (g:=y) (positive r hc) S.corr_isProb
    ((mul_le_mul_of_nonneg_left (sub_le_comm.mp e.le) (by norm_num)).trans (enough r hc hb)) hr
  have q : a*C * amp r a C ≤ 1 := by
    rw [mul_comm a C,mul_assoc,Tide.scale r hc]
    exact tiny_one _
  have g := (mul_le_mul_of_nonneg_right hc (positive r hc)).trans q
  obtain ⟨_,_,_,hz,⟨u⟩⟩ := lift (s:=s) (o:=o) D offer scale ht g
  exact h (read u hz (Tide.scale r hc).le)

theorem code {e : Relay.Code N M} (offer : Offer w (s.board o) c a₀) (scale : a₀*(72/100)=a)
    (read : Phase3Gap.Point.Reading c C) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (tiny r))
    (win : (Relay.Code.game w s e o).coValue = 1) :
    Duo.Result (Relay.Code.game w s e o) N M (2*r+b) := by
  have q : (Relay.Code.game w s e o).qValue ≤ 1 - tiny (2*r+b) := by
    change (Relay.Code.game w s e o).toGame.qValue ≤ _
    rw [← (Relay.Code.labels w s e o).q_eq]
    exact sound_frame offer scale _ _ read hc hb h
  refine ⟨?_,rfl,rfl,rfl,rfl,Relay.Code.count w s e o,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

#print axioms sound_frame
#print axioms code
end
end MIPStar.Connes.Phase3Wing.Ray
