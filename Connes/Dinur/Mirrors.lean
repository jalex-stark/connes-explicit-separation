import Connes.Dinur.TicketPerfect
import Connes.Win.Projective

/-! A single list of PVMs, accessible and exactly consistent on both
sides. The witness is the same one used for the Ticket score. -/
namespace MIPStar.Connes.Dinur.Ticket
open Square Win Fold65 Crown
noncomputable section
set_option maxHeartbeats 360000

variable {G : Type} [Group G]

theorem mirror_effect (j : G) (hc : ∀ g : G, j*g = g*j)
    (v : I → G) (n : ℤ) (x : I → ℤ) :
    effect .L v n x (state j) = effect .R v n x (state j) := by
  simp only [state,map_smul,traceVec,map_sum,map_sub,effect_apply .L,effect_R,
    ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (x k : ℂ),mul_one,one_mul,hc, mul_assoc (v i) (v k)⁻¹ j]

abbrev Z := X ⊕ Y

def v (s : Solution G) : Z → I → G := Sum.elim (leftV s) (rightV s)
def normSq : Z → ℤ := Sum.elim leftN (fun _ => 2)
def coeff : Z → I → I → ℤ := Sum.elim leftC rightC

theorem complete_all (z : Z) : Complete (coeff z) (normSq z) := by
  cases z with
  | inl _ => exact complete _
  | inr _ => exact right_complete _

theorem lengths (z : Z) (a : I) : lengthSq (coeff z a) = normSq z := by
  rcases z with (x|t)|(y|t)
  · exact alice_length _ _
  · exact edge_length _ _ _
  · exact edge_length _ _ _
  · exact edge_length _ _ _

def bothSides (s : Solution G) : CoStrategy Z Z I I (H G) where
  ψ := state s.j
  norm_ψ := state_norm _ s.nontrivial
  alice z a := effect .L (v s z) (normSq z) (coeff z a)
  bob z a := effect .R (v s z) (normSq z) (coeff z a)
  alice_pos _ _ := effect_pos .L _ (complete_all _).pos _
  bob_pos _ _ := effect_pos .R _ (complete_all _).pos _
  alice_sum _ := effect_sum .L _ (complete_all _)
  bob_sum _ := effect_sum .R _ (complete_all _)
  comm _ _ _ _ := commute _ _ _ _ _ _

def Mirrored : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : CoStrategy Z Z I I H),
    (∀ z a, IsStarProjection (S.alice z a) ∧ IsStarProjection (S.bob z a) ∧
      S.alice z a S.ψ = S.bob z a S.ψ) ∧
    ∀ x y a b, spec.game.toGame.V (spec.x x) (spec.y y) a b = false →
      S.corr (.inl x) (.inr y) a b = 0

theorem mirrored : Mirrored := by
  obtain ⟨G,_,⟨s⟩⟩ := solution
  refine ⟨H G,inferInstance,inferInstance,inferInstance,bothSides s,?_,?_⟩
  · intro z a
    exact ⟨projective .L _ _ (complete_all z).pos (lengths z a),
      projective .R _ _ (complete_all z).pos (lengths z a),
      mirror_effect s.j s.central _ _ _⟩
  · intro x y a b h
    have lose : check x y a b = false := by
      apply Bool.eq_false_iff.mpr
      intro q
      have eq := (spec.win x y a b).mpr ⟨pair_mem x y,q⟩
      exact Bool.false_ne_true (h.symm.trans eq)
    have zero := vanish s x y a b lose
    simp only [CoStrategy.corr,bothSides,v,normSq,coeff,Sum.elim_inl,Sum.elim_inr,zero,
      inner_zero_right,Complex.zero_re]

#print axioms mirror_effect
#print axioms mirrored
end
end MIPStar.Connes.Dinur.Ticket
