module

public import Connes.Weighted.Transport
public import Connes.Weighted.Tests
public import Connes.Weighted.Dyadic

@[expose] public section
/-! Telescope the 26 endpoint tests at the rank-normalized tolerance.
All strong equations cost at most 44 occurrences including the residual.
The negative equation uses the actual sign in both dimensions. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Matrix FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {B : Base d} {P : CMatrix d} {F : Matrix (Fin d) (Fin P.rank) ℂ}
  {U : Six P.rank} {r s : ℝ}

structure Coupled (B : Base d) (P : CMatrix d) (F : Matrix (Fin d) (Fin P.rank) ℂ)
    (U : Six P.rank) (r s : ℝ) : Prop where
  proj : IsStarProjection P
  frame : Fᴴ * F = 1
  range : F * Fᴴ = P
  tests : Passed P (r * hsNorm P) (targetTest B)
  a : Lift F B.a U.a r
  b : Lift F B.b U.b r
  c : Lift F B.c U.c r
  rot : Lift F B.r U.r r
  t : Lift F B.t U.t r
  z : Lift F B.z U.z s

namespace Coupled
variable [NeZero d] [NeZero P.rank] (h : Coupled B P F U r s)
  {x x' : UnitaryMatrix d} {y y' : UnitaryMatrix P.rank} {α β τ : ℝ}
include h

theorem test (hx : Lift F x y α) (hx' : Lift F x' y' β)
    (hw : WeightedNear P (r*hsNorm P) x x') (ht : α+β+r ≤ τ) :
    Near τ y y' :=
  (lift_pair h.proj h.frame h.range hx hx' hw).mono ht

theorem trivial (hx : Lift F x y α)
    (hw : WeightedNear P (r*hsNorm P) x 1) (ht : α+0+r ≤ τ) :
    Near τ y 1 :=
  h.test hx (Lift.one _) hw ht

theorem strong (hr : 0 ≤ r) : U.Strong (64*r) := by
  have d1 := h.rot.ad h.c
  have e := h.rot.inv.ad h.c
  have u := h.rot.ad h.t
  have v := h.rot.inv.ad h.t
  have p := h.t.ck u
  have q := u.ck v
  constructor
  · exact h.trivial (h.a.pow 19) (h.tests 0) (by norm_num; linarith only [hr])
  · exact h.trivial (h.b.pow 19) (h.tests 1) (by norm_num; linarith only [hr])
  · exact h.trivial (h.c.pow 19) (h.tests 2) (by norm_num; linarith only [hr])
  · exact h.trivial (h.rot.pow 3) (h.tests 3) (by norm_num; linarith only [hr])
  · exact h.trivial (h.rot.ck h.a) (h.tests 4) (by linarith only [hr])
  · exact h.trivial (h.rot.ck h.b) (h.tests 5) (by linarith only [hr])
  · exact h.trivial (h.c.ck d1) (h.tests 6) (by linarith only [hr])
  · exact h.trivial ((h.a.ck h.b).ck h.a) (h.tests 7) (by linarith only [hr])
  · exact h.trivial ((h.a.ck h.b).ck h.b) (h.tests 8) (by linarith only [hr])
  · exact h.trivial ((h.c.ck h.a).ck h.a) (h.tests 9) (by linarith only [hr])
  · exact h.trivial ((h.c.ck h.a).ck h.c) (h.tests 10) (by linarith only [hr])
  · exact h.trivial ((h.b.ck h.c).ck h.c) (h.tests 11) (by linarith only [hr])
  · exact h.trivial ((h.b.ck h.c).ck h.b) (h.tests 12) (by linarith only [hr])
  · exact h.trivial (h.t.ck p) (h.tests 13) (by linarith only [hr])
  · exact h.trivial (u.ck p) (h.tests 14) (by linarith only [hr])
  · exact h.test (q.ck p) u (h.tests 15) (by linarith only [hr])
  · exact h.trivial (h.t.ck h.a) (h.tests 16) (by linarith only [hr])
  · exact h.trivial (h.t.ck h.b) (h.tests 17) (by linarith only [hr])
  · exact h.trivial (h.t.ck h.c) (h.tests 18) (by linarith only [hr])
  · exact h.trivial (h.t.ck e) (h.tests 19) (by linarith only [hr])
  · exact h.test (h.t.ad d1) ((h.c.ck h.a).ck (h.b.ck d1)) (h.tests 20)
      (by linarith only [hr])

theorem inputs (hr : 0 ≤ r) (hs : r ≤ s) : U.Inputs (64*r) (64*s) := by
  refine ⟨⟨h.strong hr,?_,?_,?_,?_⟩,?_⟩
  · exact h.trivial (h.z.ck h.a) (h.tests 21) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.b) (h.tests 22) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.c) (h.tests 23) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.rot) (h.tests 24) (by linarith only [hr,hs])
  · have l := h.t.ad h.z
    have g := (h.rot.ad h.c).ad l
    exact h.test (g.ck l) (Lift.neg _) (h.tests 25) (by linarith only [hr,hs])

end Coupled

#print axioms Coupled.inputs
end MIPStar.Connes.Weighted
