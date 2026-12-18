module

public import Connes.MuxRules
public import Connes.Win.Main

@[expose] public section
/-! MUX §9. One magic square, with Bob allowed to read a row as well
as a column. All required zero overlaps are integer identities. -/
namespace MIPStar.Connes.Mux
open Square (J I)
open Win Finset

def direction : J ⊕ J → I → I → ℤ :=
  Sum.elim (fun j => bob (some j) j) alice

def scale : J ⊕ J → ℤ := Sum.elim (fun _ => 2) size

theorem complete (y : J ⊕ J) : Complete (direction y) (scale y) := by
  cases y with
  | inl j => exact bob_complete (some j) j
  | inr r => exact alice_complete r

def dot (x y : I → ℤ) : ℤ :=
  y 0*x 0+y 1*x 1+y 2*x 2+y 3*x 3

set_option maxHeartbeats 900000 in
theorem disjoint : ∀ (r : J) (j : J ⊕ J) (u v : I),
    compareBit r j u v = false → dot (alice r u) (direction j v) = 0 := by
  intro r j
  rcases j with j | j <;> revert r j <;> decide

noncomputable section
variable {G : Type} [Group G] {j : G}

def compass (j : G) (hne : j ≠ 1) : CoStrategy J (J ⊕ J) I I (H G) where
  ψ := state j
  norm_ψ := state_norm j hne
  alice x a := effect .L (fun _ => 1) (size x) (alice x a)
  bob y b := effect .R (fun _ => 1) (scale y) (direction y b)
  alice_pos _ _ := effect_pos .L _ (alice_complete _).pos _
  bob_pos _ _ := effect_pos .R _ (complete _).pos _
  alice_sum _ := effect_sum .L _ (alice_complete _)
  bob_sum _ := effect_sum .R _ (complete _)
  comm _ _ _ _ := Win.commute _ _ _ _ _ _

theorem rescale (w : ℤ) (x : I → ℤ) :
    effect .R (fun _ => (1 : G)) w x = ((w:ℂ)⁻¹*2) • effect .R (fun _ => (1 : G)) 2 x := by
  rw [effect,effect,smul_smul]
  norm_num [mul_assoc]

attribute [local irreducible] effect in
theorem compass_ok (hne : j ≠ 1) (hc : ∀ g : G, j*g = g*j)
    (r : J) (y : J ⊕ J) (u v : I) (h : compareBit r y u v = false) :
    (compass j hne).corr r y u v = 0 := by
  have hz : effect .L (fun _ => 1) (size r) (alice r u)
      (effect .R (fun _ => 1) 2 (direction y v) (state j)) = 0 := by
    apply effect_zero hc
    intro t
    simp only [inv_one,mul_one,← Finset.sum_smul]
    have k : ∑ i, ((direction y v i:ℂ) * (alice r u i:ℂ)) = 0 := by
      exact_mod_cast (show ∑ i, direction y v i * alice r u i = 0 from by
        rw [Fin.sum_univ_four]
        exact disjoint r y u v h)
    rw [k,zero_smul]
  simp only [CoStrategy.corr,compass]
  rw [rescale (scale y),_root_.smul_apply,map_smul,hz,smul_zero,
    inner_zero_right,Complex.zero_re]

#print axioms compass_ok
end
end MIPStar.Connes.Mux
