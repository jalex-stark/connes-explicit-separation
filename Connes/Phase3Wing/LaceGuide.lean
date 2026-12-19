import Connes.Phase3Wing.LaceAngle

/-! Recover the guide on the original state. Only the secondary
comparisons of the synthesized triples pay the completion price. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
  {A B C : M k} {P : Obs d} {a b c : Fin w}

def Ready (_g : Registers T Q δ) (r : Request w) : Prop :=
  ∃ Z, Plays T Q Z r (25000000*δ) ∧ Square.Close (40*δ) (active Z*T) (T*Clip.read Q r.key)

theorem add_test (v : IsStarProjection B) (u : IsStarProjection C)
    (h : Meet T P A B (536*δ)) (m : Square.Close (40*δ) (active P*T) (T*A))
    (t : Square.Close (24998500*δ) (T*A*B) (T*A*C)) (n : 0 ≤ δ) :
    Meet T P A C (25000000*δ) := by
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
    (t : AtVec T (49990000*δ) (g.u p * g.u q) (g.u r))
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

theorem triple (h : Vein.Evidence g s) (i : Fin l)
    (t : linked (s i) a b = true) (x y : Bool)
    (u : Law g (a,0) (b,0) (c,0)) :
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

variable {n m u : ℕ}
  {s' : Scheme u w} {z : Guide (l+u) w n m} {D : Board n m} {p : Wire.Plan n w}
theorem recover (h : Vein.Evidence g s) (e : ∀ i, Ready g (s' i))
    (o : Recipe (l+u) w) (a : allowed (Fin.append s s') o = true) (r : retained l o = true) :
    Ready g (target (Fin.append s s') o) := by
  have y := g.nonneg
  have cop (x : Pin w) : Copy T (Clip.read Q x) δ := ⟨_,g.left_proj x,g.agree x⟩
  cases o with
  | use i =>
    change Ready g (Fin.append s s' i)
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      obtain ⟨Z,t⟩ := h j
      exact ⟨Z,t.mono (by linarith),t.key.mono (by linarith)⟩
    · intro j
      rw [Fin.append_right]
      exact e j
  | solo p => exact Lace.solo g p
  | both p t i =>
    have le : i.val < l := of_decide_eq_true r
    let j : Fin l := ⟨i.val,le⟩
    change linked (Fin.append s s' i) p.1 t.1 = true at a
    rw [show i = Fin.castAdd u j from rfl,Fin.append_left] at a
    obtain ⟨Z,v,b⟩ := Refine.build y (Clip.proj Q p) (Clip.proj Q t)
      (cop p) (cop t) (h.near p t j a)
    refine ⟨Z,⟨b.mono (by linarith),?_⟩,b⟩
    intro q a
    simp only [target,List.mem_singleton] at a
    subst q
    exact ⟨b.mono (by linarith),v.on.trans (by linarith),v.off.trans (by linarith)⟩

theorem bad {P : Obs d} {D : Request w} (h : Plays T Q P D (25000000*δ))
    (m : Square.Close (40*δ) (active P*T) (T*Clip.read Q D.key)) (n : 0 ≤ δ)
    {y : Fin w} {a : J} {b : K} (e : Clip.forbids D y a b = true) :
    size (face P a*T*reply (Q y) b) ≤ 25000000*δ := by
  simp only [Clip.forbids,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.any_eq_true] at e
  rcases e with ⟨rfl,e⟩ | ⟨t,g,rfl,e⟩
  · exact (inactive m e).trans (by linarith)
  · exact cond_bad (h.tests t g) e

theorem play (h : Vein.Evidence g s) (e : ∀ i, Ready g (s' i))
    (j : directPairs l z = true) (a : permits (Fin.append s s') z = true)
    (v : Clip.enough (Fin.append s s') z D p = true)
    (d : Refine.Direct D p (Fin.append s s') z) :
    ∃ t : Wire.Play D p T (25000000*δ), Refine.Keys t (40*δ) := by
  have n := g.nonneg
  choose P hp he using fun x => Lace.recover h e (z x) (authorize a x) (directPairs.at_guide j x)
  have fix (r) (q : r ∈ Wire.rules D p) (i j) (v' : r.accept i j = false) :
      size (face (P r.x) i*T*reply (Q r.y) j) ≤ 25000000*δ :=
    Lace.bad (hp r.x) (he r.x) n (clash v q v')
  refine ⟨⟨P,Q,by positivity,fix⟩,by positivity,?_,?_⟩
  · intro x i
    have k := he (mainQ x i)
    rw [d.row] at k
    exact k
  · intro y i
    have k := he (checkQ y i)
    rw [d.box] at k
    exact k

#print axioms play
end
end MIPStar.Connes.Phase3Wing.Lace
