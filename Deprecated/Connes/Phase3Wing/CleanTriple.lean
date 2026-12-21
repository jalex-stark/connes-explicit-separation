import Deprecated.Connes.Phase3Wing.CleanAngle
import Connes.Phase3Wing.CleanKey

/-! Secondary comparisons have a larger tolerance than the primary
comparison. For the new third letter pay the discrepancy of the two
conditioned products once. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
  {A B C : M k} {P : Obs d} {a b c : Fin w}

def Ready (_g : Registers T Q δ) (r : Request w) : Prop :=
  ∃ Z, Plays T Q Z r (6592*δ) ∧ Square.Close (40*δ) (active Z*T) (T*Clip.read Q r.key)

theorem add_test (v : IsStarProjection B) (u : IsStarProjection C)
    (h : Meet T P A B (536*δ)) (m : Square.Close (40*δ) (active P*T) (T*A))
    (t : Square.Close (5440*δ) (T*A*B) (T*A*C)) (n : 0 ≤ δ) :
    Meet T P A C (6592*δ) := by
  have i := (Wire.skip h.on).symm.add (Wire.at_zero h.off).symm
  rw [add_zero,← Matrix.add_mul,← Matrix.add_mul] at i
  have j := (i.trans (m.rproj v)).trans t
  refine ⟨m.mono (by linarith),?_,?_⟩
  · have z := j.rproj u.one_sub
    rw [Matrix.mul_assoc _ C (1-C),show C*(1-C) = 0 by
      rw [mul_sub,mul_one,u.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at z
    exact (Wire.of_zero z).trans (by linarith)
  · have w := j.rproj u
    rw [Matrix.mul_assoc _ C C,u.isIdempotentElem.eq] at w
    have e := (m.rproj u).trans w.symm
    rw [active,Matrix.add_mul,Matrix.add_mul,Square.Close] at e
    change size (P.P 0*T*C + P.P 1*T*C - P.P 0*T*C) ≤ _ at e
    rw [show ∀ A B : Rect d k, A+B-A = B by intros; abel] at e
    exact le_trans e (by linarith)

theorem ready {p q r : Pin w}
    (t : AtVec T (10560*δ) (g.u p * g.u q) (g.u r))
    (h : Near T (Clip.read Q p) (Clip.read Q q) δ) :
    Ready g ⟨p,[q,r]⟩ := by
  have n := g.nonneg
  have copy (x : Pin w) : Copy T (Clip.read Q x) δ :=
    ⟨_,g.left_proj x,g.agree x⟩
  obtain ⟨z,v,m⟩ := Refine.build n (Clip.proj Q _) (Clip.proj Q _) (copy p) (copy q) h
  refine ⟨z,⟨m.mono (by linarith),?_⟩,m⟩
  intro x hx
  change x ∈ [q,r] at hx
  rw [List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨m.mono (by linarith),v.on.trans (by linarith),v.off.trans (by linarith)⟩
  · exact add_test (Clip.proj Q _) (Clip.proj Q _) v m
      ((Refine.slot g t).mono (by linarith)) n

theorem triple (h : Verified g s) (i : Fin l)
    (t : linked (s i) a b = true) (x y : Bool)
    (u : Settled g (a,0) (b,0) (c,0)) :
    Ready g ⟨(a,Trit.bit x),[(b,Trit.bit y),(c,Trit.bit (x ^^ y))]⟩ :=
  ready (signed_pair x y u) (h.near (a,Trit.bit x) (b,Trit.bit y) i t)

theorem solo (g : Registers T Q δ) (p : Pin w) : Ready g ⟨p,[]⟩ := by
  have n := g.nonneg
  refine ⟨trit (g.left_proj p) (g.left_proj p) le_rfl,⟨?_,?_⟩,?_⟩
  · rw [trit_act]
    exact (g.agree p).mono (by linarith)
  · simp
  · rw [trit_act]
    exact g.agree p

#print axioms add_test
#print axioms triple
end
end MIPStar.Connes.Phase3Wing.Refine
