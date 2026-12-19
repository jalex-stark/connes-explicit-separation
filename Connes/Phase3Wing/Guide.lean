import Connes.Phase3Wing.Block

/-! Recover binary pairs and singletons using only the original verified
data. The expensive completed trits are needed solely by direct uses. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross Prism
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k l w n m a b j r i t u : ℕ} {δ η : ℝ}
  {Q : Clip.Bits w k} {s : Scheme l w} {s' : Scheme u w} {f : Plan l w}
  {T : Rect d k} {g : Registers T Q δ}
  {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w}

def retained (l : ℕ) : Recipe j w → Bool
  | .both _ _ i => decide (i.val < l)
  | _ => true

def directPairs (l : ℕ) (z : Guide j w n m) : Bool :=
  (List.finRange ((n+m)*2)).all fun i => retained l (z (idxA.symm i))

theorem directPairs.at_guide (h : directPairs l z = true) (x : A n m) :
    retained l (z x) = true := by
  have t := List.all_eq_true.mp h (idxA x) (by simp)
  simpa only [Equiv.symm_apply_apply] using t

def Extra (_g : Registers T Q δ) (s' : Scheme u w) (η : ℝ) : Prop :=
  ∀ i, ∃ Z, Plays T Q Z (s' i) η

theorem recover (h : Verified g s) (e : Extra g s' η) (b : 640*δ ≤ η)
    (o : Recipe (l+u) w) (a : allowed (Fin.append s s') o = true) (r : retained l o = true) :
    ∃ Z, Plays T Q Z (target (Fin.append s s') o) η := by
  have y := g.nonneg
  have cop (x : Pin w) : Copy T (Clip.read Q x) δ := ⟨_,g.left_proj x,g.agree x⟩
  cases o with
  | use i =>
    change ∃ Z, Plays _ _ Z (Fin.append s s' i) _
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      obtain ⟨Z,t⟩ := h j
      exact ⟨Z,t.mono (by linarith)⟩
    · intro j
      rw [Fin.append_right]
      exact e j
  | solo p =>
    obtain ⟨P,j,v⟩ := cop p
    refine ⟨trit j j le_rfl,?_,?_⟩
    · rw [trit_act]
      exact v.mono (by linarith)
    · simp [target]
  | both p t i =>
    have le : i.val < l := of_decide_eq_true r
    let j : Fin l := ⟨i.val,le⟩
    change linked (Fin.append s s' i) p.1 t.1 = true at a
    rw [show i = Fin.castAdd u j from rfl,Fin.append_left] at a
    obtain ⟨Z,v⟩ := Clip.build y (Clip.proj Q p) (Clip.proj Q t) (cop p) (cop t) (h.near p t j a)
    refine ⟨Z,Plays.mono ?_ b⟩
    refine ⟨v.key,?_⟩
    intro q a
    simp only [target,List.mem_singleton] at a
    subst q
    exact v

theorem play (h : Verified g s) (e : Extra g s' η) (b : 640*δ ≤ η)
    (j : directPairs l z = true) (a : permits (Fin.append s s') z = true)
    (v : Clip.enough (Fin.append s s') z c p = true) :
    Nonempty (Wire.Play c p T (3*η)) := by
  have n : 0 ≤ η := by linarith only [g.nonneg,b]
  choose P hp using fun x => recover h e b (z x) (authorize a x) (directPairs.at_guide j x)
  refine ⟨P,Q,by positivity,?_⟩
  intro r q i j v'
  exact (hp r.x).bad n (clash v q v')

#print axioms play
end
end MIPStar.Connes.Phase3Wing
