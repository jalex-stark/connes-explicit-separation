import Connes.Phase3Gap.EstuaryRoot
import Connes.Phase3Gap.EstuarySector
import Connes.Phase3Gap.Minor

/-! Compare the 19-step word with the cube of the rotation before
restriction. Only the final order test needs the chosen sector. -/
namespace MIPStar.Connes.Phase3Gap.EstuaryTurn
open Square Crest BlockBias BlockBias.Saber
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z S : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

structure Before (R : U d → U d → Prop) (z a r i : U d) : Prop where
  lamp_a : R (z*a*z⁻¹*a⁻¹) 1
  lamp_r : R (z*r*z⁻¹*r⁻¹) 1
  rot : R (r*a*r⁻¹*a⁻¹) 1
  ord : R (i*i*(i*i)*(i*i)*a) (r*r*r)

section
variable (m : ∀ i, Moves Z η 1 (X i) (Y i))
  (h₁ : Bound Z η 16 (X 16*X 16*X 16*(X 0)⁻¹) 1)
  (h₂ : Bound Z η 16 (X 0*X 0*X 0*(X 17)⁻¹) 1)
  (h₃ : Bound Z η 16 (X 17*X 16*X 17*(X 1)⁻¹) 1)
  (p : 0 ≤ η)
include m h₁ h₂ h₃

theorem order :
    let i := X 0*X 0*X 0
    Bound Z η 936 (i*i*(i*i)*(i*i)*X 0) (X 1*X 1*X 1) := by
  have v := EstuaryRoot.cubic (m 0) h₁
  have a := EstuaryRoot.third (m 0) h₁
  have r := EstuaryRoot.turn (m 0) (m 1) (m 16) (m 17) h₁ h₂ h₃
  have b := ((m 0).mul (m 0)).mul (m 0)
  have e := v.mul v b
  have f := b.mul b
  have u := (((e.mul e f).mul e f).mul a (m 0))
  have w := (r.mul r (m 1)).mul r (m 1)
  rw [show X 16 ^ 9 * X 16 ^ 9 * (X 16 ^ 9 * X 16 ^ 9) *
    (X 16 ^ 9 * X 16 ^ 9) * X 16 ^ 3 = X 16 ^ 19 * X 16 ^ 19 * X 16 ^ 19 by group] at u
  exact u.trans w.symm

theorem rotation : Bound Z η 394 (X 1*X 0*(X 1)⁻¹*(X 0)⁻¹) 1 := by
  have r := EstuaryRoot.turn (m 0) (m 1) (m 16) (m 17) h₁ h₂ h₃
  have a := EstuaryRoot.third (m 0) h₁
  have u := (((r.mul a (m 0)).mul (r.inv (m 1)) (m 1).inv).mul (a.inv (m 0)) (m 0).inv)
  rw [show X 16 ^ 19 * X 16 ^ 3 * (X 16 ^ 19)⁻¹ * (X 16 ^ 3)⁻¹ = 1 by group] at u
  exact u

include p in
theorem prepare {z : U d} {w : U k} (mz : Moves Z η 1 z w)
    (e : Bound Z η 18 (z*X 16*z⁻¹*(X 16)⁻¹) 1) :
    Before (Bound Z η 936) z (X 0) (X 1) (X 0*X 0*X 0) := by
  have a := EstuaryRoot.third (m 0) h₁
  have r := EstuaryRoot.turn (m 0) (m 1) (m 16) (m 17) h₁ h₂ h₃
  refine ⟨(replace_right a (m 0) mz (Minor.central e (m 16) 3)).weaken (by decide) p,
    (replace_right r (m 1) mz (Minor.central e (m 16) 19)).weaken (by decide) p,
    (rotation m h₁ h₂ h₃).weaken (by decide) p,order m h₁ h₂ h₃⟩
end

theorem transport {z a r i : U d} (p : 0 ≤ η) (t : size S = 1)
    (gain : ∀ {b : ℕ} (x y : U d), Bound Z η b x y →
      Bound S η (ExactSector.bump (b+(b+2*255))) x y)
    (h : Before (Bound Z (((113:ℕ):ℝ)*η) 936) z a r i)
    (v : Bound (echo S) η 419897 (link r r * link r r * link r r) 1) :
    Cyclic.Core (Bound (echo S) (15021*η) 48) (link z 1) (link a a) (link r r) (link i i) := by
  rw [← Fare.rescale] at h
  have pass {x y : U (d*d)} {b : ℕ} (u : Bound (echo S) η b x y) (e : b ≤ 721008) :
      Bound (echo S) (15021*η) 48 x y :=
    AtVec.mono (u.weaken e p) (by push_cast; linarith only [p])
  constructor
  · simp only [link_mul,link_inv,one_mul,inv_one,mul_one,mul_inv_cancel]
    exact pass (original t (gain _ _ h.lamp_a)) (by decide)
  · simp only [link_mul,link_inv,one_mul,inv_one,mul_one,mul_inv_cancel]
    exact pass (original t (gain _ _ h.lamp_r)) (by decide)
  · simp only [link_mul,link_inv]
    exact pass (unsigned t (gain _ _ h.rot)) (by decide)
  · have w := gain _ _ h.ord
    have m : Bound (echo S) η (ExactSector.bump (936*113+(936*113+2*255)))
        (link (i*i*(i*i)*(i*i)*a) (i*i*(i*i)*(i*i)*a)) (link (r*r*r) (r*r*r)) :=
      echo_vec t w w
    simp only [link_mul] at v ⊢
    exact pass (m.trans v) (by decide)

theorem result (m : ∀ i, Moves Z η (LaneSaber.fee i) (X i) (Y i)) (p : 0 ≤ η)
    (h : RillSaber.Inputs (Bound Z η) X (-1)) (t : size S = 1)
    (gain : ∀ {b : ℕ} (x y : U d), Bound Z η b x y →
      Bound S η (ExactSector.bump (b+(b+2*255))) x y)
    (v : EstuarySector.Inputs (Bound (echo S) η) (lampFree X) (-1)) :
    Cyclic.TestCore (Cyclic.State (echo S)) (60084*η) (Cyclic.Lift (restore (lampFree X))) := by
  have f (i : Fin 20) : Moves Z (((113:ℕ):ℝ)*η) 1 (X i) (Y i) :=
    moves ((m i).weaken ((show ∀ j, LaneSaber.fee j ≤ 113 by decide) i) p)
  have up {n : ℕ} {x y : U d} (b : Bound Z η n x y) (e : n ≤ 16*113) :
      Bound Z (((113:ℕ):ℝ)*η) 16 x y := by
    rw [← Fare.rescale]
    exact b.weaken e p
  have b {z : U d} {w : U k} := prepare (z:=z) (w:=w) f (up h.c7 (by decide)) (up h.c8 (by decide)) (up h.c9 (by decide)) (by positivity)
  have c := up h.c3 (by decide)
  have l := b (f 9) (c.weaken (by decide) (by positivity))
  have u := (c.conjugate (f 9).inv).flip
  have w := b (f 9).inv (by convert u using 1; group)
  have j : Bound (echo S) η 419897
      (link (X 1) (X 1) * link (X 1) (X 1) * link (X 1) (X 1)) 1 := v.c10
  have g := transport p t gain l j
  have g' := transport p t gain w j
  rw [show link (X 9)⁻¹ (1:U d) = (link (X 9) 1)⁻¹ by rw [link_inv,inv_one]] at g'
  simp only [← link_mul] at g g'
  rw [show (60084:ℝ)*η = 2*(2*(15021*η)) by ring]
  exact Cyclic.triple (by positivity) (Cyclic.double (by positivity) g g')

#print axioms result
end
end MIPStar.Connes.Phase3Gap.EstuaryTurn
