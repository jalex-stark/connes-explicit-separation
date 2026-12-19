import Connes.Phase3Wing.VeinFrames
import Connes.Phase3Wing.CleanGuide

/-! The secondary comparison can be synthesized from a parity relation.
Only the two original signs need low-cost mirrors. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Foil Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q (84000*δ)} {s : Scheme l w}
  {A B C : M k} {P : Obs d} {a b c : Fin w}

def Ready (_g : Registers T Q (84000*δ)) (r : Request w) : Prop :=
  ∃ Z, Plays T Q Z r (24000000*δ) ∧ Square.Close (40*(84000*δ)) (active Z*T) (T*Clip.read Q r.key)

theorem add_test (v : IsStarProjection B) (u : IsStarProjection C)
    (h : Meet T P A B (536*(644*δ))) (m : Square.Close (40*(644*δ)) (active P*T) (T*A))
    (t : Square.Close (23000000*δ) (T*A*B) (T*A*C)) (n : 0 ≤ δ) :
    Meet T P A C (24000000*δ) := by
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

theorem ready {p q r : Pin w} (g : Registers T Q (84000*δ))
    (t : Square.Close (23000000*δ) (T*Clip.read Q p*Clip.read Q q)
      (T*Clip.read Q p*Clip.read Q r))
    (n : 0 ≤ δ) (a : Copy T (Clip.read Q p) (644*δ))
    (b : Copy T (Clip.read Q q) (644*δ))
    (h : Near T (Clip.read Q p) (Clip.read Q q) (644*δ)) :
    Ready g ⟨p,[q,r]⟩ := by
  obtain ⟨z,v,m⟩ := Refine.build (by positivity) (Clip.proj Q _) (Clip.proj Q _) a b h
  refine ⟨z,⟨m.mono (by linarith),?_⟩,m.mono (by linarith)⟩
  intro x hx
  change x ∈ [q,r] at hx
  rw [List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨m.mono (by linarith),v.on.trans (by linarith),v.off.trans (by linarith)⟩
  · exact Vein.add_test (Clip.proj Q _) (Clip.proj Q _) v m t n

theorem solo (g : Registers T Q (84000*δ)) (p : Pin w) : Ready g ⟨p,[]⟩ := by
  have n := g.nonneg
  refine ⟨trit (g.left_proj p) (g.left_proj p) le_rfl,⟨?_,?_⟩,?_⟩
  · rw [trit_act]
    exact (g.agree p).mono (by linarith)
  · simp
  · rw [trit_act]
    exact g.agree p

section
open BlockWing.Span Prism
variable {X : Fin 98 → Obs d} {Q : Clip.Bits 61 k}
  {g : Registers T Q (84000*δ)} {a b c : Fin 61}

theorem triple (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (i : Fin 98) (x y : Bool) (u : Foil.Law T Q a b c (23000000*δ))
    (t : linked (cut scheme early 1 i) a b = true)
    (j : (early a).stage ≤ 1) (l : (early b).stage ≤ 1) :
    Ready g ⟨(a,Trit.bit x),[(b,Trit.bit y),(c,Trit.bit (x ^^ y))]⟩ := by
  have e := Balance.rung early_valid Balance.direct ev n
  obtain ⟨z,h⟩ := Layer.obtain_model early_valid e 0 (by decide)
  have cop (p : Pin 61) (r : (early p.1).stage ≤ 1) : Copy T (Clip.read Q p) (644*δ) := by
    have c := z.agree p
    simp only [Clip.read,standin,if_pos r] at c
    exact ⟨_,z.left_proj p,c⟩
  have v := h.near (a,Trit.bit x) (b,Trit.bit y) i t
  simp only [Clip.read,standin,if_pos j,if_pos l] at v
  exact Vein.ready g (Foil.select x y u) n (cop _ j) (cop _ l) v

end
#print axioms triple
end
end MIPStar.Connes.Phase3Wing.Vein
