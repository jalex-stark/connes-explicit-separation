import Connes.Dinur.BridgePath.List
import Mathlib.Data.ZMod.Basic

/-! The standard finite binary register and its character-evaluation basis. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Matrix

abbrev Bits (m : ℕ) := Fin m → ZMod 2

def bit (z : ZMod 2) : Bool := decide (z ≠ 0)

theorem bit_add : ∀ z w : ZMod 2, bit (z+w) = (bit z ^^ bit w) := by decide +kernel

theorem bit_inj : Function.Injective bit := by
  change ∀ ⦃z w : ZMod 2⦄, bit z = bit w → z = w
  decide +kernel

def dot (m : ℕ) : Twist (Bits m) where
  bit u w := bit (u ⬝ᵥ w)
  left w := fun u v => by simp only [add_dotProduct, bit_add]
  right u := fun w v => by simp only [dotProduct_add, bit_add]

theorem dot_symm (m : ℕ) (u w : Bits m) : (dot m).bit u w = (dot m).bit w u :=
  congrArg bit (dotProduct_comm u w)

theorem dot_inj (m : ℕ) : Function.Injective (dot m).bit := by
  intro u w h
  funext i
  have hv : bit (u ⬝ᵥ Pi.single i 1) = bit (w ⬝ᵥ Pi.single i 1) := congrFun h (Pi.single i 1)
  simpa only [dotProduct_single_one] using bit_inj hv

theorem bits_card (m : ℕ) : Fintype.card (Bits m) = 2^m := by
  change Fintype.card (Fin m → ZMod 2) = _
  rw [Fintype.card_pi_const, ZMod.card]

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
#print axioms dot_inj
#print axioms Twist.read
#print axioms character_card
end MIPStar.Connes.Dinur.BridgePath
