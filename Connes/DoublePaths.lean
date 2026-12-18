module

public import Connes.DoubleOuter
public import Connes.NineSync

@[expose] public section
/-! DOUBLE §2. A three-edge path inside a fixed pair of inner
colors transmits one bit between any two of its endpoints. -/
namespace MIPStar.Connes.Double
open Square Matrix
open Duo (Site edge)
open Win (sign colsign)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles} {c : Test}

def path (w : Roles) (u v : Site) : Prop :=
  ∃ a b : Site, w.row a = w.row u ∧ w.col b = w.col v ∧ edge u b ∧ edge a b ∧ edge a v

structure Reps (w : Roles) where
  x : J → Site
  y : J → Site
  rx : ∀ i, w.row (x i) = i
  cy : ∀ j, w.col (y j) = j
  first : ∀ u j, path w u (y j)
  last : ∀ i v, path w (x i) v

def cut (p : Meter Letter d) (f : Bits) := (p.post Prod.fst).post f

theorem other (p : Meter Letter d) (f : Bits) (b : Bool) :
    (cut p f).P (!b) = 1 - (cut p f).P b := by
  rw [eq_sub_iff_add_eq]
  cases b <;> simpa [Fintype.sum_bool,add_comm] using (cut p f).ok.total

def bitA (j : J) : Bits := fun a => sign a j
def bitB (j i : J) : Bits := fun a => colsign a j i

namespace Middle
variable (s : Middle w c T δ) (r : Reps w)

theorem link (u v : Site) (h : edge u v) (b : Bool) :
    Square.Close (2*δ) ((cut (s.p u) (bitA (w.col v))).P b * T)
      (T * (cut (s.q v) (bitB (w.col v) (w.row u))).P b) := by
  let f := bitA (w.col v)
  let g := bitB (w.col v) (w.row u)
  have m (i j : Bool) (e : i ≠ j) :
      size ((cut (s.p u) f).P i*T*(cut (s.q v) g).P j) ≤ δ := by
    rw [cut,cut,Nine.twice,Nine.twice]
    apply s.hit _ _ h
    intro a t ha ht
    have l : sign a.1 (w.col v) ≠ colsign t.1 (w.col v) (w.row u) := by
      intro l
      exact e (ha.symm.trans (l.trans ht))
    simp [test,l]
  have x := m b (!b) (by cases b <;> decide)
  have y := m (!b) b (by cases b <;> decide)
  rw [other] at x y
  exact Nine.two_blocks x y

theorem along (u v : Site) (h : path w u v) (b : Bool) :
    Square.Close (6*δ) ((cut (s.p u) (bitA (w.col v))).P b * T)
      (T * (cut (s.q v) (bitB (w.col v) (w.row u))).P b) := by
  obtain ⟨a,z,e,f,h₁,h₂,h₃⟩ := h
  have x := s.link u z h₁ b
  have y := s.link a z h₂ b
  have t := s.link a v h₃ b
  rw [f] at x
  rw [e,f] at y
  rw [e] at t
  exact ((x.trans y.symm).trans t).mono (by linarith)

#print axioms along
end Middle
end
end MIPStar.Connes.Double
