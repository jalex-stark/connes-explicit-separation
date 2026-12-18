module

public import Connes.Sync.Mirror
public import Connes.TritGame
public import Connes.Sync.Four
public import Connes.TritViews
public import Connes.SquarePerfect

@[expose] public section
/-! Both members of the commuting strategy measure the same signed
four-way views on the state of the regular representation. -/
namespace MIPStar.Connes.Sync

open Square Trit
open Win hiding K size
noncomputable section

theorem row_dot : ∀ r a b, a ≠ b →
    alice r b 0 * alice r a 0 + alice r b 1 * alice r a 1 +
      alice r b 2 * alice r a 2 + alice r b 3 * alice r a 3 = 0 := by decide

variable {n m : ℕ} {c : Board n m} {G : Type} [Group G] {j : G}
  {z : Fin m → K → G} {v : Fin n → I → G}

theorem rescale (w : I → G) (r : ℤ) (y : I → ℤ) :
    effect .R w r y = ((r : ℂ)⁻¹ * 2) • effect .R w 2 y := by
  simp only [effect,smul_smul,mul_assoc,Int.cast_ofNat]
  norm_num

attribute [local irreducible] effect in
theorem row_zero (hc : ∀ g : G, j*g = g*j) (w : I → G) (r : J) (a b : I) (h : a ≠ b) :
    effect .L w (Win.size r) (alice r a)
      (effect .R w (Win.size r) (alice r b) (state j)) = 0 := by
  rw [rescale,_root_.smul_apply,map_smul]
  apply smul_eq_zero_of_right
  apply effect_zero hc
  intro t
  simp only [inv_mul_cancel,one_mul,← Finset.sum_smul]
  have g : ∑ i, ((alice r b i : ℂ) * alice r a i) = 0 := by
    rw [Fin.sum_univ_four]
    exact_mod_cast row_dot r a b h
  rw [g,zero_smul]

/-- Both Alice and Bob can measure a row or a column. The unused fibre
coordinate is fixed to zero before grouping the outcomes. -/
def both (c : Board n m) (z : Fin m → K → G) (v : Fin n → I → G) (j : G) (hj : j ≠ 1) :
    CoStrategy (Q n m) (Q n m) I I (H G) where
  ψ := state j
  norm_ψ := state_norm j hj
  alice x a := effect .L (potential c z v (x,0)) (scale c (x,0)) (view c (x,0) a)
  bob y b := effect .R (potential c z v (y,0)) (scale c (y,0)) (view c (y,0) b)
  alice_pos x _ := effect_pos .L _ (view_complete c (x,0)).pos _
  bob_pos y _ := effect_pos .R _ (view_complete c (y,0)).pos _
  alice_sum x := effect_sum .L _ (view_complete c (x,0))
  bob_sum y := effect_sum .R _ (view_complete c (y,0))
  comm _ _ _ _ := commute _ _ _ _ _ _

attribute [local irreducible] effect in
theorem copies (c : Board n m) (z : Fin m → K → G) (v : Fin n → I → G) (hj : j ≠ 1)
    (hc : ∀ g : G, j*g = g*j) : Copies (both c z v j hj) := by
  rintro (x|y) a b h
  · exact row_zero hc _ _ _ _ h
  · exact copy_zero hc _ _ _ _ _ h

attribute [local irreducible] effect in
theorem bad4 (hj : j ≠ 1) (hj₂ : j*j = 1) (hc : ∀ g : G, j*g = g*j)
    (u : ∀ y t, c.col y = some t → ∀ p, z y p = 1) (h : c.Fits j z v)
    (x y : Q n m) (a b : I) (e : test4 c x y a b = false) :
    (both c z v j hj).corr x y a b = 0 := by
  rcases x with x|x <;> rcases y with y|y <;> try contradiction
  have t := forbidden_zero j hj₂ hc _ _ _ _ _
    (fun r f => ⟨c.matchCol y r f,u y r f⟩) a b (h.forbidden x y a b e)
  simp only [CoStrategy.corr,both,potential,scale,view,t,inner_zero_right,Complex.zero_re]

theorem pos_sum (c : Board n m) : 0 < n+m := by
  have h := (c.X 0).isLt
  omega

end
end MIPStar.Connes.Sync
