import Connes.Phase3Wing.CleanTriple

/-! Transfer the primary comparisons through the guide without widening
them to the tolerance of the secondary comparisons. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l n m u : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
  {s' : Scheme u w} {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w}

theorem recover (h : Verified g s) (e : ∀ i, Ready g (s' i))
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
  | solo p => exact Refine.solo g p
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

theorem bad {P : Obs d} {D : Request w} (h : Plays T Q P D (6592*δ))
    (m : Square.Close (40*δ) (active P*T) (T*Clip.read Q D.key)) (n : 0 ≤ δ)
    {y : Fin w} {a : J} {b : K} (e : Clip.forbids D y a b = true) :
    size (face P a*T*reply (Q y) b) ≤ 6592*δ := by
  simp only [Clip.forbids,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    List.any_eq_true] at e
  rcases e with ⟨rfl,e⟩ | ⟨t,g,rfl,e⟩
  · exact (inactive m e).trans (by linarith)
  · exact cond_bad (h.tests t g) e

structure Keys (t : Wire.Play c p T η) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  row : ∀ x i, Square.Close δ (active (t.X x i)*T) (T*t.W x (Trit.key c x) i)
  box : ∀ y i, Square.Close δ (active (t.Y y i)*T)
    (T*t.W (c.X 0) (c.color y) (Wire.phase (c.color y) i))

structure Direct (c : Board n m) (p : Wire.Plan n w) (s : Scheme l w)
    (z : Guide l w n m) : Prop where
  row : ∀ x i, (target s (z (mainQ x i))).key = (p.addr x (Trit.key c x),i)
  box : ∀ y i, (target s (z (checkQ y i))).key =
    (p.addr (c.X 0) (c.color y),Wire.phase (c.color y) i)

theorem play (h : Verified g s) (e : ∀ i, Ready g (s' i))
    (j : directPairs l z = true) (a : permits (Fin.append s s') z = true)
    (v : Clip.enough (Fin.append s s') z c p = true)
    (d : Direct c p (Fin.append s s') z) :
    ∃ t : Wire.Play c p T (6592*δ), Keys t (40*δ) := by
  have n := g.nonneg
  choose P hp he using fun x => Refine.recover h e (z x) (authorize a x) (directPairs.at_guide j x)
  have fix (r) (q : r ∈ Wire.rules c p) (i j) (v' : r.accept i j = false) :
      size (face (P r.x) i*T*reply (Q r.y) j) ≤ 6592*δ :=
    Refine.bad (hp r.x) (he r.x) n (clash v q v')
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
end MIPStar.Connes.Phase3Wing.Refine
