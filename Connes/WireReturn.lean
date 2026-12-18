module

public import Connes.WireRead

@[expose] public section
/-! WIRE §3. The shadow supplies the old box measurement on the left.
Its yes event must either disagree with the selected sign or start a
losing three-projection path. -/
namespace MIPStar.Connes.Wire.Play

open Square Matrix Trit
noncomputable section
variable {d k n m w : ℕ} {δ : ℝ} {T : Rect d k} {c : Board n m} {s : Plan n w}
  (t : Play c s T δ)

def E (y : Fin m) (q l : K) :=
  pick (face (t.Y y q) 0) l * pick (active (t.Y y 0)) q

theorem branch (y : Fin m) (q : K) :
    Square.Close (6*δ) (pick (active (t.Y y 0)) q*T) (active (t.Y y q)*T) := by
  fin_cases q
  · exact (Square.Close.refl _).mono (mul_nonneg (by norm_num) t.nonneg)
  · have a := compl (t.box_mirror y 0)
    have b := (t.box_mirror y 1).symm
    rw [show phase (c.color y) 1 = opp (phase (c.color y) 0) from
      (show ∀ j, phase j 1 = opp (phase j 0) by decide) _,W,reply,pick_other] at b
    exact (a.trans b).mono (by linarith)

theorem shadow_close (y : Fin m) (q l : K) :
    Square.Close (6*δ) (t.E y q l*T) (t.G y q l*T) := by
  have u := (t.branch y q).lproj (pick_mul _ (face_proj (t.Y y q) 0) l)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,face_out] at u
  exact u

theorem attack (x : Fin n) (y : Fin m) (f : y ∈ c.choices x) {h : J} (u : key c x ≠ h)
    (v : live c x h = true) (p i q l : K)
    (g : c.check x y (label (key c x) p i) (box (c.col y) q l) = false) :
    size (t.G y q l*T*t.D x h p i) ≤ 19*δ := by
  let r := split (c.color y) (label (key c x) p i)
  have a := t.loses x u v (check_live c x y _ _ g) p i (opp r) (diff r).symm
  have z := at_zero a
  have b := z.lproj (face_proj (t.Y y q) (slot l))
  rw [Matrix.mul_zero,← Matrix.mul_assoc,← Matrix.mul_assoc] at b
  have e := of_zero b
  have w := t.box_test f g
  have d := shrink (shrink w (t.proj x (key c x) p)) (pick_mul _
    (t.proj x h (split h (label (key c x) p 0))) i)
  have k : t.G y q l*T*t.D x h p i =
      t.G y q l*T*t.W x (c.color y) r*t.D x h p i +
      t.G y q l*T*t.W x (c.color y) (opp r)*t.D x h p i := by
    rw [W,W,reply,reply,pick_other,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    abel
  rw [k]
  apply (ThomGame.Analysis.rectHSNorm_add_le _ _ _).trans
  rw [Matrix.mul_assoc _ _ (pick _ _)] at d
  exact (add_le_add d e).trans (by linarith)

theorem joint (x : Fin n) (y : Fin m) (f : y ∈ c.choices x) {h : J} (u : key c x ≠ h)
    (v : live c x h = true) (p i q l : K)
    (g : c.check x y (label (key c x) p i) (box (c.col y) q l) = false) :
    size (t.E y q l*T*t.D x h p i) ≤ 25*δ := by
  have a := ((t.shadow_close y q l).rproj (t.proj x (key c x) p)).rproj
    (pick_mul _ (t.proj x h (split h (label (key c x) p 0))) i)
  rw [Matrix.mul_assoc _ _ (pick _ _),Matrix.mul_assoc _ _ (pick _ _)] at a
  have b := t.attack x y f u v p i q l g
  exact a.bound.trans ((add_le_add b le_rfl).trans (by linarith))

#print axioms joint

end
end MIPStar.Connes.Wire.Play
