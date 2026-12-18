module

public import Connes.TritTest

@[expose] public section
/-! TRIT §3. The two ternary measurements for one question have
approximately complementary active branches on the state. A different
box can witness this on each physical side. -/
namespace MIPStar.Connes.Trit.Probe

open Matrix Square Win
noncomputable section

variable {d k n m : ℕ} {δ : ℝ} {T : Rect d k} {c : Board n m}
  (s : Probe c T δ) {x : Fin n} {y : Fin m} {p : K} {b : I}

theorem slot_zero (P : Obs d) : face P (slot 0) = P.P 0 := rfl
theorem slot_one (P : Obs d) : face P (slot 1) = P.P 1 := rfl
theorem face_two (P : Obs d) : face P 2 = hidden P := rfl

theorem miss (h : y ∈ c.choices x) (g : ∀ i, extend c x p y b (slot i) = false) :
    size (active (s.row x p)*T*s.tag y b) ≤ 2*δ := by
  rw [active,Matrix.add_mul,Matrix.add_mul,two_mul]
  have a := s.original h (g 0)
  have b := s.original h (g 1)
  rw [slot_zero] at a
  rw [slot_one] at b
  exact (ThomGame.Analysis.rectHSNorm_add_le _ _ _).trans (add_le_add a b)

theorem hit (h : y ∈ c.choices x) (g : extend c x p y b 2 = false) :
    size (hidden (s.row x p)*T*s.tag y b) ≤ δ := by
  have a := s.original h g
  rw [face_two] at a
  exact a

theorem aligned (f : Fixed c x p y) (e : side (c.col y) b = p) :
    Close (3*δ) (active (s.row x 1)*(T*s.tag y b)) (hidden (s.row x 0)*(T*s.tag y b)) := by
  have u := f.offered
  rw [Close,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rcases f.exclusive b e with ⟨a,g⟩ | ⟨a,g⟩
  · exact (size_sub_le _ _).trans ((add_le_add (s.miss u g) (s.hit u a)).trans
      (by linarith))
  · have k : active (s.row x 1)*T*s.tag y b - hidden (s.row x 0)*T*s.tag y b =
        active (s.row x 0)*T*s.tag y b - hidden (s.row x 1)*T*s.tag y b := by
      simp only [hidden,Matrix.sub_mul,Matrix.one_mul]
      abel
    rw [k]
    exact (size_sub_le _ _).trans ((add_le_add (s.miss u g) (s.hit u a)).trans
      (by linarith))

theorem side_close (h : covered c = true) (x : Fin n) (p : K) :
    Close (24*δ) (active (s.row x 1)*(T*pick (s.C (key c x)) p))
      (hidden (s.row x 0)*(T*pick (s.C (key c x)) p)) := by
  obtain ⟨y,g⟩ := choose_box h x p
  have u := s.sum_ind y p
  rw [g.color] at u
  have a := u.symm.lproj (active_proj (s.row x 1))
  have hb : IsStarProjection (hidden (s.row x 0)) := (active_proj (s.row x 0)).one_sub
  have b := u.lproj hb
  have j := (s.aligned g (side_box (c.col y) p 0)).add (s.aligned g (side_box (c.col y) p 1))
  rw [← Matrix.mul_add (active _),← Matrix.mul_add (hidden _)] at j
  unfold ind at a b
  exact ((a.trans j).trans b).mono (by linarith)

theorem branches (h : covered c = true) (x : Fin n) :
    Close (48*δ) (active (s.row x 1)*T) (hidden (s.row x 0)*T) := by
  have a := (s.side_close h x 0).add (s.side_close h x 1)
  rw [← Matrix.mul_add (active _),← Matrix.mul_add (hidden _),
    ← Matrix.mul_add T,pick_sum,Matrix.mul_one] at a
  exact a.mono (by linarith)

#print axioms aligned
#print axioms branches

end
end MIPStar.Connes.Trit.Probe
