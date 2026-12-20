import Connes.Dinur.BridgeFiber.Bits

/-! Exact cardinality of finite affine positions with unrestricted matrices. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber

theorem card_coordinate_maps (K : Type) [Field K] (n : ℕ)
    (W : Type) [AddCommGroup W] [Module K W] [Fintype W]
    [Fintype ((Fin n → K) →ₗ[K] W)] :
    Fintype.card ((Fin n → K) →ₗ[K] W) = Fintype.card W ^ n := by
  let e : (Fin n → W) ≃ₗ[K] ((Fin n → K) →ₗ[K] W) :=
    (Pi.basisFun K (Fin n)).constr K
  rw [Fintype.card_congr e.symm.toEquiv, Fintype.card_fun, Fintype.card_fin]

namespace Widths

variable {X X' : Type} (D : Widths X) (K : Type) [Field K] [Fintype K]
  [Fintype (D.Index K →ₗ[K] D.Word K)]

theorem card_maps (hK : Fintype.card K = 2 ^ D.q) :
    Fintype.card (D.Index K →ₗ[K] D.Word K) = 2 ^ (D.b * D.r / D.q) := by
  have hw : Fintype.card (D.Word K) = 2 ^ D.r := card_coordinates K hK D.qr
  rw [card_coordinate_maps K (D.b / D.q) (D.Word K), hw, ← pow_mul,
      ← Nat.mul_div_assoc _ D.qb, Nat.mul_comm D.r D.b]

theorem card_seed (hK : Fintype.card K = 2 ^ D.q) :
    Fintype.card (Seed K (D.Index K) (D.Word K)) = 2 ^ (D.b * D.r / D.q + D.r) := by
  have hw : Fintype.card (D.Word K) = 2 ^ D.r := card_coordinates K hK D.qr
  rw [Fintype.card_prod, D.card_maps K hK, hw, pow_add]

theorem positions (E : Widths X') (L : Type) [Field L] [Fintype L]
    [Fintype (E.Index L →ₗ[L] E.Word L)]
    (hK : Fintype.card K = 2 ^ D.q) (hL : Fintype.card L = 2 ^ E.q) :
    Fintype.card (Seed K (D.Index K) (D.Word K) × Seed L (E.Index L) (E.Word L)) =
      2 ^ (D.b * D.r / D.q + D.r + E.b * E.r / E.q + E.r) := by
  rw [Fintype.card_prod, D.card_seed K hK, E.card_seed L hL, ← pow_add,
      Nat.add_assoc _ _ E.r]

end Widths

#print axioms Widths.card_maps
#print axioms Widths.card_seed
#print axioms Widths.positions

end MIPStar.Connes.Dinur.BridgeFiber
