import Deprecated.Connes.SyncScore.StrongBase
import Deprecated.Connes.SyncScore.Setup

/-! Declarations formerly in `Connes.SyncScore.Strong` that no main theorem uses. -/

/-! Relabel the latent binary event strategy while preserving all excluded cells. -/
namespace MIPStar.Connes.SyncScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open EventScore (Left Right)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

variable (G : Game X Y A B) (e : Bool ≃ B)

variable {G e}

theorem Strong.model (h : Strong G e) : Model G e := by
  obtain ⟨H,_,_,_,S,p,q,r,s⟩ := h
  exact ⟨H,_,_,_,S,p,(fun x y i a _ => q x y i a),r,s⟩

variable {U V C : Type} [Fintype U] [Fintype V] [Fintype C] [DecidableEq C]

theorem Strong.pull (h : Strong G e) (D : Game U V C B)
    (l : U → X) (r : V → Y) (f : C ≃ A)
    (hf : ∀ x y a b, D.V x y a b = false → G.V (l x) (r y) (f a) b = false) :
    Strong D e := by
  obtain ⟨H,_,_,_,S,p,q,t,s⟩ := h
  let j : Right U V C → Right X Y A := Sum.map r (Option.map (Prod.map l (⇑f)))
  let R : CoStrategy (Right U V C) (Right U V C) Bool Bool H :=
    { ψ := S.ψ
      norm_ψ := S.norm_ψ
      alice := fun x => S.alice (j x)
      bob := fun y => S.bob (j y)
      alice_pos := fun _ _ => S.alice_pos _ _
      bob_pos := fun _ _ => S.bob_pos _ _
      alice_sum := fun _ => S.alice_sum _
      bob_sum := fun _ => S.bob_sum _
      comm := fun _ _ _ _ => S.comm _ _ _ _ }
  refine ⟨H,_,_,_,R,fun x a b => p (j x) a b,fun x y a b hv =>
    q _ _ _ _ (hf x y a b hv),?_,?_⟩
  · intro x a b hv
    exact t (l x) (f a) (f b) (f.injective.ne hv)
  · intro x
    refine Eq.trans ?_ (s (l x))
    exact Fintype.sum_equiv f _ _ fun a => rfl

end MIPStar.Connes.SyncScore
