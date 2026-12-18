module

public import Connes.DoubleInner
public import Connes.DoublePlacement

@[expose] public section
/-! DOUBLE §3. Reconstruct a single question per old row even if
some comparisons use different copies of that row. -/
namespace MIPStar.Connes.Double
open Square Matrix
open Mux (Meter)
noncomputable section
variable {d k n m : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles} {c : Weft.Play n m}
    {p : Plan n m}

def marks (a i : I) := decide (i = a)

theorem yes (t : Meter I d) (a : I) :
    (t.post (marks a)).P true = (t.post id).P a := by
  simp [Meter.post,Meter.bunch,marks]

theorem no (t : Meter I d) (a : I) :
    (t.post (marks a)).P false = 1 - (t.post id).P a := by
  rw [eq_sub_iff_add_eq,← yes t a]
  simpa [Fintype.sum_bool,add_comm] using (t.post (marks a)).ok.total

namespace Delivered
variable (s : Delivered w (p.board c) T δ) (e : p.Valid w c)

theorem mirror {u v : Slot} (h : reach w u v) {x : Fin n} (a : I)
    (hu : p.left u = some x) (hv : p.right v = some (.inr x)) :
    Square.Close (2*δ) (((s.p u).post id).P a*T) (T*((s.q v).post id).P a) := by
  have q (b f : Bool) (d : b ≠ f) := s.hit u v h (marks a) (marks a) b f (by
    intro i j hi hj
    have t : i ≠ j := fun w => d (hi.symm.trans ((congrArg (marks a) w).trans hj))
    simp [Plan.board,hu,hv,Plan.verify,t])
  have l := q true false (by decide)
  have r := q false true (by decide)
  rw [yes,no] at l
  rw [no,yes] at r
  exact Nine.two_blocks l r

include e in
theorem back (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) (a : I) :
    Square.Close (4*δ) (((s.p (p.x x)).post id).P a*T) (((s.p (p.pass x y)).post id).P a*T) := by
  obtain ⟨u,_,v|⟨t,q,z⟩⟩ := e.all x y h
  · rw [v]
    exact (Square.Close.refl _).mono (by linarith only [s.pos])
  exact ((s.mirror q a (e.first x) t).trans (s.mirror z a u t).symm).mono (by linarith)

def trial (h : p.Valid w c) : Weft.Trial c T (160*δ) where
  P x := (s.p (p.x x)).obs id
  Q y := (s.q (p.y y)).obs id
  pos := mul_nonneg (by norm_num) s.pos
  test x y t a b z := by
    obtain ⟨i,j,_⟩ := h.all x y t
    have m := s.hit _ _ j id id a b (by
      intro u v hu hv
      change u = a at hu
      change v = b at hv
      simp [Plan.board,Plan.verify,i,h.last,hu,hv,z])
    have f := ((s.back h x y t a).rproj (((s.q (p.y y)).post id).proj b)).bound
    apply (mul_le_mul_of_nonneg_left f (show (0:ℝ) ≤ 32 by norm_num)).trans
    linarith only [m]

#print axioms trial
end Delivered
end
end MIPStar.Connes.Double
