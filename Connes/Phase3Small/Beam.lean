import Connes.Phase3Small.BeamInner

/-! Transport a site report to its center. A representative needs no
movement. Otherwise charge each of the two retained sign axes according
to the center path that the axis actually uses. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix
open Duo (Site)
open Double (Test bitA bitB cut)

open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

theorem pair {A B : M d} {C D : M k} {ε η : ℝ}
    (a : IsStarProjection A) (f : IsStarProjection D)
    (h : Square.Close ε (A*T) (T*C)) (l : Square.Close η (B*T) (T*D)) :
    Square.Close (ε+η) (A*B*T) (T*(C*D)) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc T]
  have s := l.lproj a
  rw [← Matrix.mul_assoc _ T] at s
  exact (s.trans (h.rproj f)).mono (by linarith)

def leg (p : Frame) (u v : Site) : ℕ := if p.link u v then priceAt u v else 264

def left (r : p.Centers) (u : Site) :=
  leg p u (r.y (p.a u).1) + leg p u (r.y (p.a u).2)
    + central (p.w.row u) (p.a u).1 + central (p.w.row u) (p.a u).2

def right (r : p.Centers) (v : Site) :=
  leg p (r.x (p.b v).1) v + leg p (r.x (p.b v).2) v
    + central (p.b v).1 (p.w.col v) + central (p.b v).2 (p.w.col v)

variable {s : Aligned p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ) (r : p.Centers) (f : Fits r)

include q in
theorem pass (u v : Site) (e : p.path u v) (b : Bool) :
    Square.Close ((leg p u v : ℝ)*δ)
      ((cut (s.p u) (bitA (p.w.col v))).P b * T)
      (T*(cut (s.q v) (bitB (p.w.col v) (p.w.row u))).P b) := by
  unfold leg
  split
  · exact q u v (by assumption) b
  exact (s.along u v e b).mono (by norm_num; linarith)

include q hd f

theorem from_left (u : Site) (a : I) :
    Square.Close ((left r u : ℝ)*δ)
      ((report (s.p (r.x (p.w.row u))) (p.left u)).P (p.left u a) * T)
      ((report (s.p u) (p.left u)).P (p.left u a) * T) := by
  have h := pass q u _ (r.first u).1 (bitA (p.a u).1 a)
  have k := pass q u _ (r.first u).2 (bitA (p.a u).2 a)
  have h' := step q hd r f (p.w.row u) (p.a u).1 (bitA (p.a u).1 a)
  have k' := step q hd r f (p.w.row u) (p.a u).2 (bitA (p.a u).2 a)
  rw [r.cy] at h k
  rw [splitA,splitA]
  have x := pair (Meter.proj _ _) (Meter.proj _ _) h k
  have y := pair (Meter.proj _ _) (Meter.proj _ _) h' k'
  exact (y.trans x.symm).mono (by unfold left; push_cast; linarith)

theorem from_right (v : Site) (b : I) :
    Square.Close ((right r v : ℝ)*δ)
      (T * (report (s.q (r.y (p.w.col v))) (p.right v)).P (p.right v b))
      (T * (report (s.q v) (p.right v)).P (p.right v b)) := by
  have h := pass q _ v (r.last v).1 (bitB (p.w.col v) (p.b v).1 b)
  have k := pass q _ v (r.last v).2 (bitB (p.w.col v) (p.b v).2 b)
  have h' := step q hd r f (p.b v).1 (p.w.col v) (bitB (p.w.col v) (p.b v).1 b)
  have k' := step q hd r f (p.b v).2 (p.w.col v) (bitB (p.w.col v) (p.b v).2 b)
  rw [r.rx] at h k
  rw [splitB,splitB]
  have x := pair (Meter.proj _ _) (Meter.proj _ _) h k
  have y := pair (Meter.proj _ _) (Meter.proj _ _) h' k'
  exact (y.symm.trans x).mono (by unfold right; push_cast; linarith)

#print axioms from_left
#print axioms from_right
end
end MIPStar.Connes.Phase3Small.Beam
