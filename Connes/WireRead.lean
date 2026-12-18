module

public import Connes.WirePaths

@[expose] public section
/-! WIRE §3. Reconstruct an old four-way question on the right.
No projection is moved through another on the same side. -/
namespace MIPStar.Connes.Wire

open Square Matrix Trit
noncomputable section
variable {d k n m w : ℕ} {δ : ℝ} {T : Rect d k} {c : Board n m} {s : Plan n w}

theorem reply_add (P : Obs d) : reply P 0+reply P 1 = 1 := pick_sum _
theorem pick_reply (P : Obs d) (r i : K) :
    pick (reply P r) i = reply P (if i = 0 then r else opp r) := by
  by_cases e : i = 0
  · simp only [pick,e,ite_true]
  · rw [pick,ite_eq_right e,ite_eq_right e]
    exact (pick_other _ _).symm

theorem small4 {A B C D : Rect d k} (a : size A ≤ 3*δ) (b : size B ≤ 3*δ)
    (c : size C ≤ 3*δ) (d : size D ≤ 3*δ) :
    size (A+B+(C+D)) ≤ 12*δ := by
  apply (ThomGame.Analysis.rectHSNorm_add_le _ _ _).trans
  have g := add_le_add ((ThomGame.Analysis.rectHSNorm_add_le _ _ _).trans (add_le_add a b))
    ((ThomGame.Analysis.rectHSNorm_add_le _ _ _).trans (add_le_add c d))
  exact g.trans (by linarith)

namespace Play
variable (t : Play c s T δ)

theorem parts (x : Fin n) :
    Square.Close (6*δ) T (t.F x 0 0*T+t.F x 0 1*T+(t.F x 1 0*T+t.F x 1 1*T)) := by
  have u := ((t.row_mirror x 0).add (t.row_mirror x 1)).symm
  rw [W,W,← Matrix.mul_add,reply_add,Matrix.mul_one] at u
  rw [← Matrix.add_mul,← Matrix.add_mul]
  exact u.mono (by linarith)

/-- The refinement of branch p uses the second matching, with its
logical output order reversed if necessary. -/
def follow (x : Fin n) (h : J) (p : K) :=
  t.W x h (split h (label (key c x) p 0))

def D (x : Fin n) (h : J) (p i : K) :=
  t.W x (key c x) p * pick (t.follow x h p) i

theorem decode (x : Fin n) {h : J} (u : key c x ≠ h) (p i : K) :
    t.D x h p i = t.W x (key c x) p * t.W x h (split h (label (key c x) p i)) := by
  rw [D,follow,W,W,pick_reply,← different _ _ u p i]

theorem loses (x : Fin n) {h j : J} (u : key c x ≠ h) (v : live c x h = true)
    (e : live c x j = true) (p i r : K) (g : split j (label (key c x) p i) ≠ r) :
    size (T*t.W x j r*t.D x h p i) ≤ 18*δ := by
  have a := t.reject x u v e _ _ g
  rw [split_label] at a
  have z := (((t.parts x).rproj (t.proj x j r)).rproj (t.proj x (key c x) p)).rproj
    (t.proj x h (split h (label (key c x) p i)))
  simp only [Matrix.add_mul] at z
  rw [t.decode x u,← Matrix.mul_assoc]
  exact z.bound.trans ((add_le_add (small4 (a 0 0) (a 0 1) (a 1 0) (a 1 1))
    le_rfl).trans (by linarith))

#print axioms loses

end Play
end
end MIPStar.Connes.Wire
