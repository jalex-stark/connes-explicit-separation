import Connes.Phase3Small.Account
import Connes.Phase3Small.WeightedLift
import Connes.Phase3Small.Restore

/-! The total miss bound saves a full amplitude bit in the first lift,
independently of how the middle roles are placed. -/
namespace MIPStar.Connes.Phase3Small.Packet
open Square Matrix
open Double (Test bitA bitB cut)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}
  (s : Packet p c T δ) (w : energy s.rates ≤ 4*δ^2)

theorem first_drift (h : 0 ≤ δ) : drift (7/2*δ) δ (21/4*δ) ≤ 122*δ := by
  unfold drift Gauge.cost
  linarith only [h]

def first (r : Transfer (s.gauge w)) : Aligned p c r.state (127*δ) where
  p u := r.left u ((s.p u.1).post Prod.snd)
  q v := r.right v ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Transfer.left,Transfer.right,read_pull,read_pull]
    apply le_trans _ (show drift (7/2*δ) δ (21/4*δ)+3*δ ≤ 127*δ by
      linarith only [first_drift s.pos,s.pos])
    apply r.send u v h _ _ a b s.pos
    rw [twice,twice]
    exact s.toRaw.preimage u.1 v.1 u.2 v.2 f g a b z
  single u v h b := by
    rw [cut,cut,twice,twice,Transfer.left,Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (show drift (7/2*δ) δ (21/4*δ)+5*δ ≤ 127*δ by
      linarith only [first_drift s.pos])
    apply r.relay _ _ u v h.1 b s.pos
    intro i j e
    rw [twice,twice]
    apply s.toRaw.preimage
    intro a t ha ht
    rw [Frame.test,decide_eq_false_iff_not]
    rintro ⟨l,y,h₁,h₂,h₃,_⟩
    exact e (ha.symm.trans ((h.2.1 l _ h₁).symm.trans (h₃.trans ((h.2.2 y _ h₂).trans ht))))

#print axioms first
end
end MIPStar.Connes.Phase3Small.Packet
