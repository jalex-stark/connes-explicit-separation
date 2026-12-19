import Connes.Phase3Wing.RayTransport

/-! Fix the final tolerance before reading the board. This lets
different parts of the same obstruction use their own error bounds. -/
namespace MIPStar.Connes.Phase3Wing.Ray
open Phase3Small Square Crown Weft
open Phase3Small.Tide (positive amp enough)
open Double (Readout Roles Test Plan)
open Phase3Small.Mask (played)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a a₀ : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

def Excludes (c : Board n m) (C : ℝ) (r : ℕ) : Prop :=
  ∀ {D K : ℕ} {Y : Rect D K} {η : ℝ}, Attempt c Y η → size Y = 1 →
    C*η ≤ tiny r → False

variable [NeZero N] [NeZero M]

theorem exclude_frame (offer : Offer w (s.board o) c a₀) (scale : a₀*(72/100)=a)
    (x : Readout N) (y : Readout M) (read : Phase3Wing.Ray.Excludes c C r) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) :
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
  exact read u hz (Tide.scale r hc).le

theorem exclude_code {e : Relay.Code N M} (offer : Offer w (s.board o) c a₀) (scale : a₀*(72/100)=a)
    (read : Phase3Wing.Ray.Excludes c C r) (hc : 858000 ≤ a*C)
    (hb : 9*(a*C)^2 ≤ (2:ℝ)^b)
    (win : (Relay.Code.game w s e o).coValue = 1) :
    Duo.Result (Relay.Code.game w s e o) N M (2*r+b) := by
  have q : (Relay.Code.game w s e o).qValue ≤ 1 - tiny (2*r+b) := by
    change (Relay.Code.game w s e o).toGame.qValue ≤ _
    rw [← (Relay.Code.labels w s e o).q_eq]
    exact exclude_frame offer scale _ _ read hc hb
  refine ⟨?_,rfl,rfl,rfl,rfl,Relay.Code.count w s e o,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

#print axioms exclude_frame
#print axioms exclude_code
end
end MIPStar.Connes.Phase3Wing.Ray
