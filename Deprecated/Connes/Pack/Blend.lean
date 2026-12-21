import Connes.Pack.Blend
import Deprecated.Connes.Pack.Game
import Deprecated.Connes.WirePerfect
import Deprecated.Connes.Sync.Raw

/-! Declarations formerly in `Connes.Pack.Blend` that no main theorem uses. -/

/-! Pack two complementary trits as a POVM. If P gives the first
trit and Q the second, the last two effects are P₂ Q₀ P₂ and the
remainder of P₂. Only the action on the state needs to be projective. -/
namespace MIPStar.Connes.Pack

open Square
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {P Q : J → Op H} {X : Op H}

variable {d w : ℕ}

namespace Source
variable {s : Layout d w} (L : Source s H)

def large : CoStrategy (Fin d) (Fin d) I I H where
  ψ := L.S.ψ
  norm_ψ := L.S.norm_ψ
  alice := join L.S.alice
  bob := join L.T.bob
  alice_pos := join_pos L.S.alice_pos L.S.alice_sum
  bob_pos := join_pos L.T.bob_pos L.T.bob_sum
  alice_sum := join_sum L.S.alice_sum
  bob_sum := join_sum L.T.bob_sum
  comm x y a b := by
    rw [← L.left]
    apply join_comm _ x a
    intro i k
    exact (join_comm (fun j l => (show Commute _ _ from L.T.comm i j k l).symm) y b).symm

end Source
end
end MIPStar.Connes.Pack
