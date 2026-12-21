import Connes.Dinur.BridgePath.Binary
import Deprecated.Connes.Dinur.BridgePath.Tests
import Deprecated.Connes.Dinur.BridgePath.Labels

/-! Declarations formerly in `Connes.Dinur.BridgePath.Binary` that no main theorem uses. -/

/-! The standard finite binary register and its character-evaluation basis. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Matrix

section Decode
variable {U : Type} [Fintype U] [AddCommGroup U] (H : Twist U)
  (hsym : ∀ u w, H.bit u w = H.bit w u) (hinj : Function.Injective H.bit)

/-- Under a nondegenerate symmetric pairing, an ordinary returned character
is equivalent to a full string of the original register. -/
def Twist.strings : U ≃ Character U where
  toFun u := ⟨H.bit u, H.right u⟩
  invFun c := Classical.choose (H.complete hsym hinj c.add)
  left_inv u := hinj (Classical.choose_spec (H.complete hsym hinj (H.right u)))
  right_inv c := by
    have hbit : Function.Injective (fun z : Character U => z.bit) := by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ h
      change a = b at h
      subst b
      rfl
    apply hbit
    exact Classical.choose_spec (H.complete hsym hinj c.add)

theorem Twist.read (c : Character U) (u : U) :
    c.bit u = H.bit u ((H.strings hsym hinj).symm c) := by
  rw [hsym u]
  exact (congrFun (Classical.choose_spec (H.complete hsym hinj c.add)) u).symm

theorem character_card (m : ℕ) : Nat.card (Character (Bits m)) = 2^m := by
  rw [← Nat.card_congr ((dot m).strings (dot_symm m) (dot_inj m)), Nat.card_eq_fintype_card,
    bits_card]

end Decode
end MIPStar.Connes.Dinur.BridgePath
