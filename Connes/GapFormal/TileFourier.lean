import Connes.GapFormal.TileExchange
import Connes.Dinur.BridgeWalsh.Norm
import Connes.Dinur.BridgeHybrid.Group

/-! costfree.tex, eq:fourier. Vector-valued Parseval for a symmetric pairing. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

open BridgeWalsh (ip ip_self ip_sym ip_sum_r ip_smul_l ip_smul_r)
open BridgeHybrid (group part)
local notation "N₂" => BridgeJoin.sq

variable (P : Pairing F V) {ι : Type} [Fintype ι]

/-- Expand the squared norm of a vector sum into real inner products (eq:fourier). -/
lemma square {I : Type} [Fintype I] (f : I → ι → ℂ) :
    N₂ (∑ i, f i) = ∑ i, ∑ j, ip (f i) (f j) := by
  rw [← ip_self,ip_sum_r]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_sym,ip_sum_r]

/-- Walsh transform of a vector array for the fixed binary pairing (eq:fourier). -/
def walsh (f : V → ι → ℂ) (u : V) :=
  ∑ i, sgn (P.twist.bit i u) • f i

omit [Fintype F] in
/-- Uniform mean square of the transform equals the original counting norm (eq:fourier). -/
lemma parseval (f : V → ι → ℂ) :
    (U V).E (fun x => N₂ (walsh P f x)) = ∑ i, N₂ (f i) := by
  simp only [walsh,square,ip_smul_l,ip_smul_r,← mul_assoc,Draw.sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Draw.scale']
  have h (j : V) :
      (U V).E (fun x => sgn (P.twist.bit j x)*sgn (P.twist.bit i x)) =
        if j = i then 1 else 0 :=
    walsh_rows P.twist P.injective j i
  simp only [h,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,ip_self]

omit [Fintype F] [Fintype ι] in
/-- The Walsh transform respects subtraction (eq:fourier). -/
lemma walsh_sub (f g : V → ι → ℂ) (u : V) :
    walsh P (fun i => f i - g i) u = walsh P f u - walsh P g u := by
  simp only [walsh,smul_sub,sum_sub_distrib]

#print axioms parseval
#print axioms walsh_sub
end MIPStar.GapFormal.ScalePrice.Tile
