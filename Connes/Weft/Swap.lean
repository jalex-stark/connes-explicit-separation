module

public import Connes.Weft.Track

@[expose] public section
/-! Each bad event in a moved row already occurs at its representative.
The two representative measurements can be read sequentially. -/
namespace MIPStar.Connes.Weft
open Square Matrix
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
    {T : Rect d k} {ε : ℝ}

theorem sampled_of_bad {x : Fin n} {y : Fin m} {a b : I} (r : c.row x = none)
    (e : c.check x y a b = false) : y ∈ c.choices x := by
  simp only [Board.check,r] at e
  cases h : c.slot x (c.color y) (Win.side (c.col y) b) with
  | none => simp [h] at e
  | some o =>
    obtain ⟨z,f⟩ := o
    have w : y = z := by
      by_contra w
      simp [h,w] at e
    subst z
    have u : y ∈ c.one x (c.color y) (Win.side (c.col y) b) := by simp [Board.one,h]
    simp only [Board.choices,r,Board.boxes,List.mem_dedup,List.mem_append]
    generalize c.color y = j at u
    generalize Win.side (c.col y) b = p at u
    fin_cases j <;> fin_cases p <;> tauto

theorem active {x : Fin n} {y : Fin m} {a b : I} (r : c.row x = none)
    (e : c.check x y a b = false) :
    (c.slot x (c.color y) (Win.side (c.col y) b)).isSome := by
  cases h : c.slot x (c.color y) (Win.side (c.col y) b) with
  | none => simp [Board.check,r,h] at e
  | some o => rfl

theorem pin_bad {x : Fin n} {y : Fin m} {a b : I} (r : c.row x = none)
    (e : c.check x y a b = false) {f : Face l} {u : Fin n}
    (h : f.Match c x u) (q : c.color y = f.axis) {v : I} (w : sign v f.axis = sign a f.axis) :
    c.check u y v b = false := by
  simp only [Board.check,r,q] at e
  simp only [Board.check,h.1,q,← (h.2 _).2,w]
  exact e

def readBit (P : Fin l → Obs d) (f : Face l) (a : I) :=
  part (P f.index) f.axis (sign a f.axis)

theorem read_proj (P : Fin l → Obs d) (f : Face l) (a : I) :
    IsStarProjection (readBit P f a) := part_proj _ _ _

theorem transfer (u : Trial (s.board c) T ε)
    (x : Fin n) {y : Fin m} {a b : I} (r : c.row x = none) (e : c.check x y a b = false)
    {f : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis) :
    size (readBit u.P f a*T*(u.Q (Fin.castAdd t y)).P b) ≤ ε/16 := by
  have w := sampled_of_bad h.1 (pin_bad r e h q (v := a) rfl)
  apply estimate
  intro i p
  refine u.test _ _ (s.known c _ y w) i b ?_
  rw [s.compare c _ y w]
  exact pin_bad r e h q p

theorem skip (u : Trial (s.board c) T ε) (i : Fin t) (a : I) :
    let r := s.moved i
    Square.Close ε (readBit u.P r.last a * readBit u.P r.first a * T)
      (readBit u.P r.first a * readBit u.P r.last a * T) := by
  refine turn (Q := u.Q (Fin.natAdd m i)) ?_ ?_ _ _
  · intro x y p
    refine u.test _ _ (s.used c _ i (by simp [Layout.uses])) x y ?_
    rw [s.sent]
    simp [MyRow.test,Face.test,p]
  · intro x y p
    refine u.test _ _ (s.used c _ i (by simp [Layout.uses])) x y ?_
    rw [s.sent]
    simp [MyRow.test,Face.test,p]

theorem restrict_factor {Z : Rect d k} {a : ℝ} (h : size Z ≤ a)
    {v : M d} (e : IsStarProjection v) : size (v*Z) ≤ a := by
  have q : Square.Close a Z 0 := by simpa only [Square.Close,sub_zero] using h
  simpa only [Square.Close,Matrix.mul_zero,sub_zero] using q.lproj e

def step (r : MyRow n l) (P : Fin l → Obs d) (a : I) : M d :=
  readBit P r.last a * readBit P r.first a

theorem step_loss (g : s.Valid c) (u : Trial (s.board c) T ε)
    (i : Fin t) {y : Fin m} {a b : I} (e : c.check (s.moved i).old y a b = false) :
    size (step (s.moved i) u.P a*T*(u.Q (Fin.castAdd t y)).P b) ≤ 2*ε := by
  obtain ⟨r,_,f,z,touched⟩ := g.rows i
  rcases touched _ _ (active r e) with q|q
  · have v := restrict_factor (transfer u _ r e f q) (read_proj u.P (s.moved i).last a)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at v
    exact v.trans (by linarith only [u.pos])
  · have v := restrict_factor (transfer u _ r e z q) (read_proj u.P (s.moved i).first a)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at v
    have d := ((skip u i a).rproj ((u.Q (Fin.castAdd t y)).proj b)).bound
    exact d.trans (by linarith only [v,u.pos])

#print axioms step_loss
end
end MIPStar.Connes.Weft
