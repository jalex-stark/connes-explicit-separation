import Deprecated.Connes.EchoRulesBase
import Connes.ClipPerfect
import Connes.Sync.Raw
import Deprecated.Connes.SyncScore.Regroup

/-! ECHO §8. For event regrouping, replace the predicate only
where the pair has zero weight. No probability of such pairs
enters the model predicate. -/
namespace MIPStar.Connes.Echo
open SyncScore
noncomputable section
variable {X Y A B Q R : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A] [Fintype Q] [Fintype R]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def complete (G : Game X Y A B) : Game X Y A B where
  w := G.w
  w_nonneg := G.w_nonneg
  V x y a b := if G.w x y = 0 then true else G.V x y a b

theorem latent (G : Game X Y A B) (e : Bool ≃ B)
    (S : CoStrategy Q Q R R H) (q : Q) (l : X → Q) (r : Y → Q)
    (f : X → R → A) (g : Y → R → B)
    (hs : ∀ q i j, i ≠ j → S.alice q i (S.bob q j S.ψ) = 0)
    (hg : ∀ x y u v, G.w x y ≠ 0 → G.V x y (f x u) (g y v) = false →
      S.alice (l x) u (S.bob (r y) v S.ψ) = 0) :
    Model G e := by
  have t : Strong (complete G) e := by
    apply regroup _ _ S q l r f g
    · intro q i j h
      by_contra z
      apply h
      simp only [CoStrategy.corr,hs _ _ _ z,inner_zero_right,Complex.zero_re]
    · intro x y u v h
      rw [complete]
      dsimp only
      split
      · rfl
      rename_i p
      apply Bool.eq_true_of_not_eq_false
      intro z
      apply h
      simp only [CoStrategy.corr,hg _ _ _ _ p z,inner_zero_right,Complex.zero_re]
  obtain ⟨E,_,_,_,T,a,b,c,d⟩ := t
  exact ⟨E,_,_,_,T,a,fun x y i v hp hv => b x y i v (by simp [complete,hp,hv]),c,d⟩

end
end MIPStar.Connes.Echo
