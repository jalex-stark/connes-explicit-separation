import Connes.Phase3Small.BitLift

/-! All aligned outer comparisons now carry a sign transfer already.
The three-edge paths charge one such transfer per edge. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Duo (Site)
open Double (Test Letter bitA bitB cut join)
open Nine (twice read_pull)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

structure Aligned (w : Frame) (c : Test) (T : Rect d k) (δ : ℝ) extends Middle w c T δ where
  single : ∀ (u v : Site), w.link u v → ∀ b : Bool,
    Square.Close δ ((cut (p u) (bitA (w.w.col v))).P b*T)
      (T*(cut (q v) (bitB (w.w.col v) (w.w.row u))).P b)

def Packet.align (s : Packet p c T δ) (r : FastLift s.square) : Aligned p c r.state (259*δ) where
  p := (s.middle r).p
  q := (s.middle r).q
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    exact ((s.middle r).hit u v h f g a b z).trans (by linarith only [s.pos])
  single u v h b := by
    change Square.Close _
      ((cut (r.left u ((s.p u.1).post Prod.snd)) (bitA (p.w.col v))).P b * _)
      (_ * (cut (r.right v ((s.q v.1).post Prod.snd)) (bitB (p.w.col v) (p.w.row u))).P b)
    rw [cut,cut,twice,twice,FastLift.left,FastLift.right,read_pull,read_pull]
    apply Square.Close.mono _ (show 127*(2*δ)+5*δ ≤ 259*δ by linarith)
    apply FastLift.relay _ _ r u v h.1 b s.pos
    intro i j e
    rw [twice,twice]
    apply s.toRaw.preimage
    intro a t ha ht
    rw [Frame.test,decide_eq_false_iff_not]
    rintro ⟨l,y,h₁,h₂,h₃,_⟩
    exact e (ha.symm.trans ((h.2.1 l _ h₁).symm.trans (h₃.trans ((h.2.2 y _ h₂).trans ht))))

#print axioms Packet.align
namespace Aligned
variable (s : Aligned p c T δ) (r : p.Centers)

theorem along (u v : Site) (h : p.path u v) (b : Bool) :
    Square.Close (3*δ) ((cut (s.p u) (bitA (p.w.col v))).P b * T)
      (T * (cut (s.q v) (bitB (p.w.col v) (p.w.row u))).P b) := by
  obtain ⟨a,z,e,f,h₁,h₂,h₃⟩ := h
  have x := s.single u z h₁ b
  have y := s.single a z h₂ b
  have t := s.single a v h₃ b
  rw [f] at x
  rw [e,f] at y
  rw [e] at t
  exact ((x.trans y.symm).trans t).mono (by linarith)

def square : Snap T (6*δ) where
  p i := (s.p (r.x i)).obs Prod.fst
  q j := (s.q (r.y j)).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  link i j b := by
    have t := s.along (r.x i) (r.y j) (r.cells i j) b
    rw [r.rx,r.cy] at t
    rw [pick_obs,pick_obs,show 6*δ/2 = 3*δ by ring]
    exact t

#print axioms square
theorem left (u : Site) (a : I) :
    Square.Close (12*δ)
      ((report (s.p (r.x (p.w.row u))) (p.left u)).P (p.left u a) * T)
      ((report (s.p u) (p.left u)).P (p.left u a) * T) := by
  have h := s.along u _ (r.first u).1 (bitA (p.a u).1 a)
  have k := s.along u _ (r.first u).2 (bitA (p.a u).2 a)
  have h' := s.along _ _ (r.cells (p.w.row u) (p.a u).1) (bitA (p.a u).1 a)
  have k' := s.along _ _ (r.cells (p.w.row u) (p.a u).2) (bitA (p.a u).2 a)
  rw [r.cy] at h k
  rw [r.rx,r.cy] at h' k'
  rw [splitA,splitA]
  have x := join (Meter.proj _ _) (Meter.proj _ _) h k
  have y := join (Meter.proj _ _) (Meter.proj _ _) h' k'
  exact (y.trans x.symm).mono (by linarith)

theorem right (v : Site) (b : I) :
    Square.Close (12*δ)
      (T * (report (s.q (r.y (p.w.col v))) (p.right v)).P (p.right v b))
      (T * (report (s.q v) (p.right v)).P (p.right v b)) := by
  have h := s.along _ v (r.last v).1 (bitB (p.w.col v) (p.b v).1 b)
  have k := s.along _ v (r.last v).2 (bitB (p.w.col v) (p.b v).2 b)
  have h' := s.along _ _ (r.cells (p.b v).1 (p.w.col v)) (bitB (p.w.col v) (p.b v).1 b)
  have k' := s.along _ _ (r.cells (p.b v).2 (p.w.col v)) (bitB (p.w.col v) (p.b v).2 b)
  rw [r.rx] at h k
  rw [r.rx,r.cy] at h' k'
  rw [splitB,splitB]
  have x := join (Meter.proj _ _) (Meter.proj _ _) h k
  have y := join (Meter.proj _ _) (Meter.proj _ _) h' k'
  exact (y.symm.trans x).mono (by linarith)

theorem replace (u v : Site) (a b : I) :
    Square.Close (24*δ)
      ((report (s.p (r.x (p.w.row u))) (p.left u)).P (p.left u a) *
        T * (report (s.q (r.y (p.w.col v))) (p.right v)).P (p.right v b))
      ((report (s.p u) (p.left u)).P (p.left u a) *
        T * (report (s.q v) (p.right v)).P (p.right v b)) := by
  have x := (s.left r u a).rproj
    ((report (s.q (r.y (p.w.col v))) (p.right v)).proj (p.right v b))
  have y := (s.right r v b).lproj ((report (s.p u) (p.left u)).proj (p.left u a))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at y
  exact (x.trans y).mono (by linarith)

#print axioms replace
end Aligned
end
end MIPStar.Connes.Phase3Small
