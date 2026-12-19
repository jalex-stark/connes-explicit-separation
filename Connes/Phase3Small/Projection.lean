import Connes.Phase3Small.Paths

/-! Carry the ordered pair of readable bits to the representatives.
Only two projections at a single site are multiplied as commuting
operators. The product on the other side is kept in a fixed order. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Duo (Site)
open Double (Test Letter bitA bitB cut join)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

/-- Report a class of inner digits and forget the payload. -/
def report (v : Meter Letter d) (f : I → Label) := (v.post Prod.fst).post f

theorem splitA (u : Site) (v : Meter Letter d) (a : I) :
    (report v (p.left u)).P (p.left u a) =
      (cut v (bitA (p.a u).1)).P (bitA (p.a u).1 a) *
      (cut v (bitA (p.a u).2)).P (bitA (p.a u).2 a) := by
  rw [cut,cut,Nine.both]
  rfl

theorem splitB (u : Site) (v : Meter Letter d) (a : I) :
    (report v (p.right u)).P (p.right u a) =
      (cut v (bitB (p.w.col u) (p.b u).1)).P (bitB (p.w.col u) (p.b u).1 a) *
      (cut v (bitB (p.w.col u) (p.b u).2)).P (bitB (p.w.col u) (p.b u).2 a) := by
  rw [cut,cut,Nine.both]
  rfl

namespace Middle
variable (s : Middle p c T δ) (r : p.Centers)

theorem left (u : Site) (a : I) :
    Square.Close (24*δ)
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
    Square.Close (24*δ)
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
    Square.Close (48*δ)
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
end Middle
end
end MIPStar.Connes.Phase3Small
