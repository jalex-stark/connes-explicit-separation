module

public import Connes.ClipQuery
public import Connes.ClipSynthesize

@[expose] public section
/-! CLIP §3. The comparisons at a question yield the matrix estimates
of Meet. Complementary questions provide mirrors for the other bits. -/
namespace MIPStar.Connes.Clip

open Matrix Square Trit ThomGame.Analysis
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ} {P : Obs d}

abbrev Bits (w k : ℕ) := Fin w → Obs k
abbrev read (Q : Bits w k) (t : Pin w) := reply (Q t.1) t.2

variable {Q : Bits w k} {s : Scheme l w} {X : Fin l → Obs d}

theorem proj (Q : Bits w k) (t : Pin w) : IsStarProjection (read Q t) :=
  pick_mul _ (yes_proj _) _

structure Plays (T : Rect d k) (Q : Bits w k) (P : Obs d) (D : Request w) (δ : ℝ) : Prop where
  key : Square.Close (3*δ) (active P*T) (T*read Q D.key)
  tests : ∀ t ∈ D.tests, Meet T P (read Q D.key) (read Q t) δ

def Raw (T : Rect d k) (Q : Bits w k) (X : Fin l → Obs d) (s : Scheme l w) (δ : ℝ) :=
  ∀ i, Plays T Q (X i) (s i) δ

theorem read_raw (f : ∀ r ∈ rules s, ∀ a b, r.accept a b = false →
    size (face (X r.x) a*T*reply (Q r.y) b) ≤ δ) : Raw T Q X s δ := by
  intro i
  have e : Square.Close (3*δ) (active (X i)*T) (T*read Q (s i).key) := by
    apply Wire.mirror
    intro a b h
    exact f _ (first s i) a b (decide_eq_false h)
  refine ⟨e,fun t g => ⟨e,?_,?_⟩⟩
  · rw [read,reply,← pick_other]
    apply f _ (next_test s i g) 0 (opp t.2)
    exact (show ∀ p, secondary p 0 (opp p) = false by decide) t.2
  · apply f _ (next_test s i g) 1 t.2
    exact (show ∀ p, secondary p 1 p = false by decide) t.2

theorem meet_flip {A B : M k} (h : Meet T P A B δ) (v : IsStarProjection B) :
    Square.Close (5*δ) (face P 1*T) (T*A*(1-B)) := by
  have b : size (face P 1*T*(1-(1-B))) ≤ δ := by rw [sub_sub_cancel]; exact h.off
  have u := (Wire.at_zero h.on).symm.add (Wire.skip b).symm
  rw [zero_add,← Matrix.add_mul,← Matrix.add_mul] at u
  exact (u.trans (h.key.rproj v.one_sub)).mono (by linarith)

theorem slot_mirror {D : Request w} (h : Plays T Q P D δ) {y : Fin w}
    (e : tagged D y = true) :
    ∃ E : M d, IsStarProjection E ∧
      Square.Close (5*δ) (E*T) (T*read Q D.key*yes (Q y)) := by
  obtain ⟨⟨u,b⟩,g,a⟩ := List.any_eq_true.mp e
  simp only [beq_iff_eq] at a
  subst u
  have t := h.tests _ g
  fin_cases b
  · exact ⟨_,face_proj P 0,meet_slot t (yes_proj (Q y))⟩
  · have l := meet_flip t (proj Q _)
    change Square.Close _ _ (T*read Q D.key*(1-(1-yes (Q y)))) at l
    rw [sub_sub_cancel] at l
    exact ⟨_,face_proj P 1,l⟩

theorem primary_copy (n : 0 ≤ δ) {D : Request w} (h : Plays T Q P D δ) :
    Copy T (yes (Q D.key.1)) δ := by
  have r := h.key.mono (show 3*δ ≤ 40*δ by linarith)
  rcases (show ∀ a : K, a = 0 ∨ a = 1 by decide) D.key.2 with a | a
  · rw [read,reply,a] at r
    exact ⟨_,active_proj _,r⟩
  · rw [read,reply,a] at r
    have t := compl r
    change Square.Close _ _ (T*(1-(1-yes (Q D.key.1)))) at t
    rw [sub_sub_cancel] at t
    exact ⟨_,(active_proj _).one_sub,t⟩

theorem mirror (n : 0 ≤ δ) (h : Raw T Q X s δ) {y : Fin w} {p : Probe l}
    (e : tells s y p = true) : Copy T (yes (Q y)) δ := by
  cases p with
  | key i =>
    simp only [tells,beq_iff_eq] at e
    subst y
    exact primary_copy n (h i)
  | pair i j =>
    simp only [tells,Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨F,f,v⟩ := slot_mirror (h i) e.1.2
    obtain ⟨G,g,u⟩ := slot_mirror (h j) e.2
    rw [e.1.1,read,reply,pick_other] at u
    change Square.Close _ _ (T*(1-read Q (s i).key)*yes (Q y)) at u
    have b := v.add u
    rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.mul_add,
      show read Q (s i).key + (1-read Q (s i).key) = 1 from add_sub_cancel _ _,
      Matrix.mul_one] at b
    have r := (f.isSelfAdjoint.add g.isSelfAdjoint).isHermitian
    exact ⟨_,matrixHalfProjection_isStarProjection _,
      (round_mirror r (yes_proj _) b).mono (by linarith)⟩

theorem supplies (n : 0 ≤ δ) (h : Raw T Q X s δ) {f : Fin w → Probe l}
    (e : supplied s f = true) (t : Pin w) : Copy T (read Q t) δ := by
  obtain ⟨y,b⟩ := t
  have v := mirror n h (List.all_eq_true.mp e y (by simp))
  fin_cases b
  · exact v
  · exact v.other

#print axioms read_raw
#print axioms supplies

end
end MIPStar.Connes.Clip
