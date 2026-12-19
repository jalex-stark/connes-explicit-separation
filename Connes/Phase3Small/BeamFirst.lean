import Connes.Phase3Small.BeamRelay
import Connes.Phase3Small.BeamFlip

namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix Sector
open Double (Test bitA bitB cut)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}
  (s : Packet w c T δ) (p : Peak s.rates) (h : energy s.rates ≤ 4*δ^2)

def first (r : Orbit.Transfer (Beam.gauge s p)) : Aligned w c r.state (88*δ) where
  p u := r.left (flip u) ((s.p u.1).post Prod.snd)
  q v := r.right (flip v) ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro α β _ _ _ _ u v e f g a b z
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply le_trans _ (show Orbit.drift (A p) (B p) (C p)+3*δ ≤ 88*δ by
      linarith only [Orbit.total p h s.pos,s.pos])
    apply r.send _ _ (near _ _ e) _ _ a b s.pos
    rw [twice,twice,Beam.cell]
    exact s.toRaw.preimage u.1 v.1 u.2 v.2 f g a b z
  single u v e b := by
    rw [cut,cut,twice,twice,Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (show Orbit.drift (A p) (B p) (C p)+41/10*δ ≤ 88*δ by
      linarith only [Orbit.total p h s.pos,s.pos])
    apply r.relay _ _ _ _ (near _ _ e.1) b s.pos
    intro i j e'
    rw [twice,twice,Beam.cell]
    apply s.toRaw.preimage
    intro a t ha ht
    rw [Frame.test,decide_eq_false_iff_not]
    rintro ⟨l,y,h₁,h₂,h₃,_⟩
    exact e' (ha.symm.trans ((e.2.1 l _ h₁).symm.trans (h₃.trans ((e.2.2 y _ h₂).trans ht))))

variable {s p h}
theorem deep {m : Mask} {v : Packet m.p c T δ}
    (t : Mask.Strong m c T δ v.p v.q) (p : Peak v.rates) (h : energy v.rates ≤ 4*δ^2)
    (r : Orbit.Transfer (Beam.gauge v p)) : Mask.Deep m (first v p h r) := by
  intro α β _ _ _ _ u v' e f g a b z
  simp only [first,Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
  apply le_trans _ (show Orbit.drift (A p) (B p) (C p)+3*δ ≤ 88*δ by
    linarith only [Orbit.total p h v.pos,v.pos])
  apply r.send _ _ (near _ _ e) _ _ a b v.pos
  rw [twice,twice,Beam.cell]
  exact Mask.preimage t u.1 v'.1 u.2 v'.2 f g a b z

#print axioms first
#print axioms deep
end
end MIPStar.Connes.Phase3Small.Beam
