import Connes.GapFormal.CircuitPair

/-! costcircuit.tex. Free Frobenius powers from individual field bits. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}
open First (Bit Frame Root binary)
open Feed (Bits)
variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

/-- Require access to every binary basis coordinate of a field expression (sec:packing). -/
def Unpacked (e : Frame F) (a : Bank F X) (f : X → F) :=
  ∀ i, Seen a (fun x => ↑₂ (e.equivFun (f x) i))

namespace Unpacked
/-- Binary coordinates remain accessible after enlargement (sec:packing). -/
lemma mono (h : Unpacked e a f) (l : a ≤ b) : Unpacked e b f :=
  fun i => (h i).mono l

/-- Evaluate a field endomorphism from the binary coordinates (sec:packing). -/
lemma raised (h : Unpacked e a f) (m : F →+* F) :
    Seen a (fun x => m (f x)) := by
  have k (b : Bit) : m (↑₂ b) = ↑₂ b := by
    rcases binary b with h|h <;> simp [h]
  refine (Seen.sum (u:=fun i x => m (e i) * ↑₂ (e.equivFun (f x) i))
    (fun i => (h i).scale _)).congr fun x => ?_
  conv_rhs => rw [← e.equivFun.symm_apply_apply (f x)]
  rw [Module.Basis.equivFun_symm_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [Algebra.smul_def,map_mul,k,mul_comm]

/-- Reconstruct the field expression from its binary coordinates (sec:packing). -/
lemma seen (h : Unpacked e a f) : Seen a f := h.raised (RingHom.id _)

end Unpacked
#print axioms Unpacked.raised
#print axioms Unpacked.seen
end MIPStar.GapFormal.ScalePrice.Circuit
