import Deprecated.Connes.Phase3Wing.Guide

/-! Appended trits need product laws only once their anticommutators
are known. Here those anticommutators fit in the ordinary commutator
budget, so no directional-price factor remains in the reconstruction. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k w l : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q r y : Pin w} {s : Scheme l w} {a b c : Fin w}

def Settled (g : Registers T Q δ) (p q r : Pin w) :=
  AtVec T (22528*δ) (g.u p * g.u q) (g.u r)

theorem settle (h : g.Branch p q r)
    (hp : Slide T (2048*δ) (g.u y) (g.u p) true)
    (hq : Slide T (2048*δ) (g.u y) (g.u q) true)
    (hr : Slide T (2048*δ) (g.u y) (g.u r) false)
    (t : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    Settled g p q r ∧ Settled g q p r := by
  have a := g.nonneg
  have w := g.complete h hp hq hr (by positivity)
  exact ⟨(t.trans w).mono (by linarith),w.mono (by linarith)⟩

theorem unsign (x y : Bool)
    (h : Settled g (a,Trit.bit x) (b,Trit.bit y) (c,Trit.bit (x ^^ y))) :
    Settled g (a,0) (b,0) (c,0) := by
  rw [Settled,bit_u,bit_u,bit_u,← twist_mul,← mul_twist,twist_xor] at h
  have t := h.signed (x ^^ y)
  rw [twist_xor,twist_xor,Bool.xor_self] at t
  exact t

theorem triple (h : Verified g s) (i : Fin l)
    (t : linked (s i) a b = true) (x y : Bool)
    (u : Settled g (a,0) (b,0) (c,0)) :
    ∃ Z, Plays T Q Z ⟨(a,Trit.bit x),[(b,Trit.bit y),(c,Trit.bit (x ^^ y))]⟩ (50336*δ) := by
  have f := h.near (a,Trit.bit x) (b,Trit.bit y) i t
  obtain ⟨Z,m⟩ := recover_triple g (signed_pair x y u) f
  exact ⟨Z,m.mono (by linarith only [g.nonneg])⟩

theorem solo (g : Registers T Q δ) (p : Pin w) :
    ∃ Z, Plays T Q Z ⟨p,[]⟩ (50336*δ) := by
  have n := g.nonneg
  refine ⟨trit (g.left_proj p) (g.left_proj p) le_rfl,?_,?_⟩
  · rw [trit_act]
    exact (g.agree p).mono (by linarith)
  · simp

#print axioms settle
#print axioms triple
end
end MIPStar.Connes.Phase3Wing
