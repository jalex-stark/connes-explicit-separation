module

public import Connes.ShardRules
public import Connes.DoubleRestore

@[expose] public section
/-! SHARD §2. Compare one selected sign through a shared right
question. This question need not have been added as a mirror. -/
namespace MIPStar.Connes.Shard
open Square Double Matrix
open Mux (Meter)
noncomputable section
variable {d k n m : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles}
    {c : Weft.Play n m} {s : Sheet n m}

theorem agree {test : Test} (D : Delivered w test T δ) {u v : Slot} (h : reach w u v)
    (f g : I → I) (e : ∀ i j, test u v i j = true → f i = g j) (a : I) :
    Square.Close (2*δ) (((D.p u).post f).P a*T) (T*((D.q v).post g).P a) := by
  have q (b z : Bool) (d : b ≠ z) :
      size (((D.p u).post f |>.post (marks a)).P b * T *
        ((D.q v).post g |>.post (marks a)).P z) ≤ δ := by
    rw [Nine.twice,Nine.twice]
    apply D.hit _ _ h
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro w
    exact d (hi.symm.trans ((congrArg (marks a) (e i j w)).trans hj))
  have l := q true false (by decide)
  have r := q false true (by decide)
  rw [yes,no] at l
  rw [no,yes] at r
  have once (t : ℕ) (p : Meter I t) (g : I → I) :
      ((p.post g).post id).P a = (p.post g).P a := by rw [Nine.twice,Function.id_comp]
  rw [once,once] at l r
  exact Nine.two_blocks l r

namespace Sheet
variable {u : Slot} {x : Fin n}

theorem read_copy (h : s.sees c u) (i j : I) (e : s.board c u (s.tag u) i j = true) :
    s.read u i = s.bit u j := by
  rw [board,decide_eq_true_eq] at e
  obtain ⟨a,t,v⟩ := e
  exact t.symm.trans (h a j v)

theorem read_main (h : s.Valid w c) (e : s.sees c u) (z : s.p.left u = some x)
    (i j : I) (f : s.board c (s.p.x x) (s.tag u) i j = true) :
    s.read u i = s.bit u j := by
  rw [board,decide_eq_true_eq] at f
  obtain ⟨a,t,v⟩ := f
  have l := h.first x
  simp only [read,l.2,clip] at t
  apply e
  rw [Plan.board,z,← l.1]
  rw [Plan.board,t] at v
  exact v

#print axioms read_main
end Sheet
end
end MIPStar.Connes.Shard
