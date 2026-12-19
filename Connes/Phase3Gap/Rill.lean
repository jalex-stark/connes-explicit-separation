import Connes.Phase3Gap.LaneStart
import Connes.CrestDelta

/-! In a closed test split the product at an intermediate vertex and
compare the two paths out of that vertex. The first edge of either
path needs only a comparison on the starting matrix. All later
edges can be paid through a common mirror. -/
namespace MIPStar.Connes.Phase3Gap.Rill
open Square Square.Attempt Crest Win Matrix AltPort
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
variable {n m d k a b t : ℕ} {ε : ℝ} {T Z : Rect d k} {c : Board n m}
  {x u : Fin n} {y : Fin m} {i j l r : I} {f h : Bool} {s : Attempt c T ε}
  {A B C D : U d} {v : U k}

theorem directly (s : Attempt c T ε) (e : c.Edge x y i j f) (g : c.Edge u y i j h) :
    Bound s.Z ε (5+2*Quick.cost j) (s.ray x i j f) (s.ray u i j h) := by
  have p := (Quick.near s e.flip).change (Quick.near s g.flip) e.flip.ne
  rw [edge,edge,plus_flip j i] at p
  have w := (Quick.transport p (Quick.incoming s j)).left (s.frame.F i)
  simp only [← mul_assoc] at w
  unfold Bound ray edge
  push_cast
  simpa only [add_mul] using w

theorem blank (e : Lane.Clear s a x i j) :
    Bound s.Z ε a 1 (s.ray x i j false) := by
  have k := (Step.one s.Z).same e
  rwa [zero_add] at k

theorem passEnd (p : Bound s.Z ε a A (s.ray x i j f)) (e : Lane.Clear s b x j l) :
    Bound s.Z ε (a+b) A (s.ray x i l f) := by
  have q := (blank e).left (s.ray x i j f)
  rw [mul_one,ray_chain,Bool.xor_false] at q
  exact p.trans q

theorem passStart (p : Bound s.Z ε a A (s.ray x i j f)) (e : Lane.Clear s b x l i)
    (m : Moves s.Z ε t A v) :
    Bound s.Z ε (b+2*t+a) A (s.ray x l j f) := by
  have q := (blank e).mul p m
  rw [one_mul,ray_chain,Bool.false_xor] at q
  exact q

theorem common (p : Bound Z ε a A B) (m : Moves Z ε b A v) :
    Match Z ε (a+2*b) A B := by
  refine ⟨v,b*ε,a*ε+b*ε,m,AtVec.to_step p.symm m,?_⟩
  push_cast
  linarith

theorem join (p : Bound Z ε a A B) (q : Match Z ε b C D) :
    Bound Z ε (a+b) (A*C) (B*D) := by
  obtain ⟨w,g,h,u,t,r⟩ := q
  have first := Square.Close.L u A
  have last := Square.Close.L t B
  rw [Square.LR,← Square.L_mul] at first last
  have z := (first.trans (Square.Close.R p w)).trans last.symm
  unfold Bound AtVec
  rw [Nat.cast_add,add_mul]
  exact z.mono (by linarith only [r])

theorem matchBound (q : Match Z ε b C D) : Bound Z ε b C D := by
  obtain ⟨_,_,_,u,t,r⟩ := q
  exact (u.same t).mono r

theorem closeLoop (p : Bound Z ε a A⁻¹ B⁻¹) (q : Bound Z ε b C D)
    (e : B*D = 1) : Bound Z ε (a+b) (A*C) 1 := by
  have d : D = B⁻¹ := by
    have k := congrArg (B⁻¹ * ·) e
    simpa only [inv_mul_cancel_left,mul_one] using k
  rw [d] at q
  have z := ((p.trans q.symm).left A).symm
  rw [mul_inv_cancel] at z
  exact z

#print axioms directly
#print axioms join
#print axioms closeLoop
end
end MIPStar.Connes.Phase3Gap.Rill
