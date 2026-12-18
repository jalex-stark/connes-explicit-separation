module

public import Connes.WireReturn
public import Connes.TritKraus

@[expose] public section
/-! WIRE §4. Recover a trusted tensor strategy with players interchanged.
The box is measured on the left and the gate on the right. -/
namespace MIPStar.Connes.Wire.Play

open Square Matrix Trit
noncomputable section
variable {d k n m w : ℕ} {δ : ℝ} {T : Rect d k} {c : Board n m} {s : Plan n w}
  (t : Play c s T δ)

def leftPOVM (y : Fin m) : POVM I (Fin d) :=
  gram (rightIndex (c.col y)) (fun a => t.E y a.1 a.2)
    (sequential (V := fun p => face (t.Y y p) 0)
      (active_proj (t.Y y 0)) (fun p => face_proj (t.Y y p) 0))

def rightPOVM (x : Fin n) (h : J) : POVM I (Fin k) :=
  gram (leftIndex (key c x)) (fun a => (t.D x h a.1 a.2)ᵀ)
    (right_sequence (V := t.follow x h)
      (yes_proj (t.Z x (key c x))) (fun p => t.proj x h (split h (label (key c x) p 0))))

theorem left_at (y : Fin m) (q l : K) :
    (t.leftPOVM y).E (box (c.col y) q l) = (t.E y q l)ᴴ*t.E y q l := by
  unfold leftPOVM
  exact gram_at (rightIndex (c.col y)) (fun a => t.E y a.1 a.2) _ (q,l)

theorem right_at (x : Fin n) (h : J) (p i : K) :
    (t.rightPOVM x h).E (label (key c x) p i) =
      ((t.D x h p i)ᵀ)ᴴ*(t.D x h p i)ᵀ := by
  unfold rightPOVM
  exact gram_at (leftIndex (key c x)) (fun a => (t.D x h a.1 a.2)ᵀ) _ (p,i)

def strategy (ht : size T = 1) (f : Fin n → J) :
    QStrategy (Fin m) (Fin n) I I (Fin d) (Fin k) :=
  ⟨Trit.vec T,normalized ht,t.leftPOVM,fun x => t.rightPOVM x (f x)⟩

theorem prob (ht : size T = 1) (f : Fin n → J) (x : Fin n) (y : Fin m) (p i q l : K) :
    (t.strategy ht f).corr y x (box (c.col y) q l) (label (key c x) p i) =
      size (t.E y q l*T*t.D x (f x) p i)^2 := by
  have e := Dilate.rect_probability (t.E y q l) (t.D x (f x) p i)ᵀ (Trit.vec T)
  rw [transpose_transpose,show Dilate.rect (Trit.vec T) = T from rfl,
    ← t.left_at,← t.right_at] at e
  exact e.symm

theorem reduce (ht : size T = 1) {f : Fin n → J}
    (e : ∀ x, key c x ≠ f x ∧ live c x (f x) = true)
    (x : Fin n) (y : Fin m) (g : y ∈ c.choices x) (a b : I) (z : c.check x y a b = false) :
    (t.strategy ht f).corr y x b a ≤ (25*δ)^2 := by
  obtain ⟨p,i,rfl⟩ := label_onto (key c x) a
  obtain ⟨q,l,rfl⟩ := box_onto (c.col y) b
  rw [prob]
  exact pow_le_pow_left₀ (ThomGame.Analysis.rectHSNorm_nonneg _ _)
    (t.joint x y g (e x).1 (e x).2 p i q l z) 2

#print axioms reduce

end
end MIPStar.Connes.Wire.Play
