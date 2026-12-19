import Connes.Phase3Gap.Skiff

/-! Repair the columns in a fixed order. A single spelling of each
visible result costs at most √2 times the old error. At hidden
comparisons use the bound on the total rejected mass of both orders. -/
namespace MIPStar.Connes.Phase3Gap.Reef
open Square Weft Bay Matrix AltPort Finset
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def hidden (s : Code m n) (x : Fin n) (y : Fin m) : Bool :=
  match s y with
  | none => false
  | some z => decide (x = z.right)

def mute (c : Play n m) (s : Code m n) : Play n m where
  choices := c.choices
  check x y a b := hidden s x y || c.check x y a b

theorem exchange (c : Play n m) (s : Code m n) (p : Code n m) :
    mute (play c p) s = play (mute c s) p := by
  unfold play mute
  congr 1
  funext x y a b
  cases hp : p x
  · simp [hp]
  · by_cases e : y ∈ c.choices x
    · cases h : hidden s x y <;> simp [e,h,hp]
    · simp [e,hp]

variable {c : Play n m} {s : Code m n}

theorem visible (h : valid (Skiff.dual c) s)
    (u : Weft.Trial (play (Skiff.dual c) s) T ε)
    (x : Fin n) (y : Fin m) (v : y ∈ c.choices x) (a b : I)
    (r : (mute c s).check x y a b = false) :
    size (observe s u.P y b*T*(u.Q x).P a)^2 ≤ (3*ε/2/32)^2 := by
  obtain ⟨d,f⟩ := Bool.or_eq_false_iff.mp r
  have w := Skiff.selected.mpr v
  cases e : s y with
  | none =>
    simp only [observe,e]
    have z := u.test _ _ w b a (by simp only [play,e,Skiff.dual]; exact f)
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (by linarith only [z,u.pos]) 2
  | some z =>
    have k : x ≠ z.right := by simpa only [hidden,e,decide_eq_false_iff_not] using d
    have t : size (part (u.P y) z.fst (sign b z.fst)*T*(u.Q x).P a)^2 ≤ 2*(ε/32)^2 := by
      apply Phase3Weft.part_bound
      intro b' j
      apply u.test _ _ w b' a
      have p := outside _ _ h e w k a j
      have q : (Skiff.dual c).check y x b a = false := f
      simp [play,e,w,k,p,q]
    simp only [observe,e]
    have g := restrict_factor (le_refl (size (part (u.P y) z.fst (sign b z.fst)*T*(u.Q x).P a)))
      (part_proj (u.P z.row) z.bit (sign b z.snd))
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at g
    exact (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) g 2).trans (by linarith only [t,sq_nonneg ε])

theorem loss (h : valid (Skiff.dual c) s)
    (u : Weft.Trial (play (Skiff.dual c) s) T ε)
    (x : Fin n) (y : Fin m) (v : y ∈ c.choices x) :
    (∑ a, ∑ b, if c.check x y a b then 0 else
      size (observe s u.P y b*T*(u.Q x).P a)^2) ≤ (37*(3*ε/2)/32)^2 := by
  have p := Fork.bound h u y x (Skiff.selected.mpr v)
  rw [sum_comm]
  apply le_trans (b:=2*(∑ b, ∑ a, if c.check x y a b then 0 else
      Fork.prob s u.P y b T ((u.Q x).P a)))
  · simp only [Finset.mul_sum]
    refine sum_le_sum fun b _ => sum_le_sum fun a _ => ?_
    split
    · simp
    · unfold Fork.prob
      linarith only [sq_nonneg (size (Fork.other s u.P y b*T*(u.Q x).P a))]
  · change (∑ b, ∑ a, if c.check x y a b then 0 else
        Fork.prob s u.P y b T ((u.Q x).P a)) ≤ _ at p
    linarith only [p,sq_nonneg ε]

def Charge (c : Play n m) (P : Fin n → Obs d) (Q : Fin m → Obs k) (T : Rect d k) (η : ℝ) :=
  ∀ x y, y ∈ c.choices x →
    (∑ a, ∑ b, if c.check x y a b then 0 else size ((P x).P a*T*(Q y).P b)^2) ≤ (37*η/32)^2

theorem repair (h : valid (Skiff.dual c) s)
    (u : Weft.Trial (Skiff.game c s) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧
      ∃ v : Weft.Trial (mute c s) Y (3*ε/2), Charge c v.P v.Q Y (3*ε/2) := by
  let w := Skiff.face u
  have t : size Tᴴ = 1 := by rw [size,rectHSNorm_conjTranspose]; exact ht
  obtain ⟨D,K,_,_,Y,P,Q,e,hp,hq,r⟩ := Dilate.rectangular (strategy h w t)
  let A : Fin m → Obs D := fun y => ⟨P y,hp y⟩
  let B : Fin n → Obs K := fun x => ⟨Q x,hq x⟩
  have eq (x : Fin n) (y : Fin m) (a b : I) :
      size ((B x).P a*Yᴴ*(A y).P b)^2 =
      size (observe s w.P y b*Tᴴ*(w.Q x).P a)^2 := by
    rw [Skiff.swap]
    refine (r y x b a).trans ?_
    have q := Dilate.rect_probability (observe s w.P y b) ((w.Q x).P a)ᵀ (Trit.vec Tᴴ)
    rw [transpose_transpose,show Dilate.rect (Trit.vec Tᴴ) = Tᴴ from rfl] at q
    exact q.symm
  have p := u.pos
  refine ⟨K,D,Yᴴ,by rw [size,rectHSNorm_conjTranspose]; exact e,⟨B,A,by positivity,?_⟩,?_⟩
  · intro x y v a b q
    have z := (eq x y a b).le.trans (visible h w x y v a b q)
    have z' := (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp z
    change 32*size ((B x).P a*Yᴴ*(A y).P b) ≤ _
    linarith only [z']
  · intro x y v
    change (∑ a, ∑ b, if c.check x y a b then 0 else size ((B x).P a*Yᴴ*(A y).P b)^2) ≤ _
    simp_rw [eq]
    exact loss h w x y v

#print axioms visible
#print axioms loss
#print axioms repair
end
end MIPStar.Connes.Phase3Gap.Reef
