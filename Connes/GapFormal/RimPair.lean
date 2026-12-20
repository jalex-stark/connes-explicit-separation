import Connes.GapFormal.RimBalance
import Connes.Dinur.BridgePath.Binary

/-! costpacked.tex. The binary pairing induced by a symmetric field pairing. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

/-- Primal coordinates for the two seed registers and their field characters (sec:packed). -/
structure Pairing (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  form : V ≃ₗ[F] Dual F V
  swap : ∀ x y, form x y = form y x

namespace Pairing

/-- Use the coordinate pairing from a specified field basis (sec:packed). -/
def ofBasis {I : Type} [Finite I] (b : Basis I F V) : Pairing F V where
  form := b.toDualEquiv
  swap x y := by
    change b.toDual x y = b.toDual.flip x y
    have h : b.toDual = b.toDual.flip := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      rw [LinearMap.flip_apply,b.toDual_apply,b.toDual_apply]
      simp only [@eq_comm I i j]
    exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

variable (P : Pairing F V)
omit [Fintype F] [Fintype V]

/-- Extract a binary pairing from the symmetric field form (sec:packed). -/
def twist : Twist V where
  bit x y := bit (digit (P.form x y))
  left z x y := by simp only [map_add,LinearMap.add_apply,digit,bit_add]
  right x y z := by simp only [map_add,digit,bit_add]

/-- The binary pairing inherits symmetry (sec:packed). -/
lemma symmetric (a b : V) : P.twist.bit a b = P.twist.bit b a := by
  simp only [twist,P.swap a b]

/-- The binary pairing separates distinct first arguments (sec:packed). -/
lemma injective : Function.Injective P.twist.bit := by
  intro x y h
  by_contra hn
  have k : P.form (x-y) ≠ 0 := fun e => hn (sub_eq_zero.mp
    (P.form.injective (e.trans (map_zero P.form).symm)))
  obtain ⟨v,hv⟩ := onto k 1
  have g : P.twist.bit (x-y) v = true := by
    simp only [twist,digit,hv,(exists_coordinate F).choose_spec]
    decide
  have a := bit_inj (congrFun h v)
  change digit (P.form x v) = digit (P.form y v) at a
  simp only [twist,map_sub,LinearMap.sub_apply,digit] at g a
  simp [a,bit] at g

/-- The sign of the binary pairing equals the field phase (sec:packed). -/
lemma value (u v : V) : (if P.twist.bit u v then (-1:ℝ) else 1) = phase (P.form u v) := by
  simp only [twist,bit,decide_eq_true_eq,phase,digit,bsign]
  rw [ite_not]

end Pairing
#print axioms Pairing.injective
#print axioms Pairing.value
end MIPStar.GapFormal.ScalePrice.Incidence
