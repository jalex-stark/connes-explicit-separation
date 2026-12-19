import LeanMipstar.Rep.Relabel

/-! Local input-dependent relabelling of a joint finite-dimensional strategy. -/
namespace MIPStar.Connes.ThinRepeat

open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

variable {X Y A B U V I J : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [Fintype I] [Fintype J]
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq I] [DecidableEq J]
  (S : QStrategy X Y A B ι κ) (l : U → X) (r : V → Y)
  (f : U → A → I) (g : V → B → J)

def qmap : QStrategy U V I J ι κ where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice u := Rep.povmMap (S.alice (l u)) (f u)
  bob v := Rep.povmMap (S.bob (r v)) (g v)

theorem qmap_accept (u : U) (v : V) (w : I → J → Bool) :
    (∑ i, ∑ j, if w i j then (qmap S l r f g).corr u v i j else 0) =
      ∑ a, ∑ b, if w (f u a) (g v b) then S.corr (l u) (r v) a b else 0 :=
  Rep.accept_relabelStrat S l r (f u) (g v) w u v

end

#print axioms qmap_accept
end MIPStar.Connes.ThinRepeat
