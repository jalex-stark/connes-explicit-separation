import Connes.GapFormal.TileShift
import Connes.GapFormal.TilePrice

/-! costfree.tex eq:fourier. The exact branch vectors with counting measure on r. -/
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
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

variable (P : Pairing F V) [DecidableEq V]


/-- Branch vector indexed by both seed outcomes (eq:fourier). -/
def branch (j r : V) :=
  (X L S P (j+r) ⊗ₖ Y R S P (j+r)) *ᵥ basisR R S v r

omit [Fintype F] in
/-- Use Parseval to recover the sum over individual translated differences (eq:fourier). -/
lemma restore_array :
    S.cubeMean (grid P L R) P.twist v unif =
      (U V).E (fun k => ∑ j, N₂ (difference L R S v P k j)) := by
  change (U V).E (fun k => (U V).E (fun x => cost P S v (grid P L R) x k)) = _
  refine Draw.cong _ fun k => ?_
  simp only [array,parseval]

omit [Fintype F] in
/-- Relabel by the right seed while retaining counting measure on the branches (eq:fourier). -/
lemma relabel :
    S.cubeMean (grid P L R) P.twist v unif =
      (U V).E (fun j => ∑ r, N₂ (basisL L S v j - branch L R S v P j r)) := by
  rw [restore_array,Draw.sum,Draw.sum]
  simp only [Draw.E,Draw.uniform,← mul_sum]
  rw [sum_comm (f:=fun r j => N₂ (basisL L S v j - branch L R S v P j r))]
  apply congrArg ((Fintype.card V:ℝ)⁻¹ * ·)
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft j)]
  have h (k : V) : j+(j+k) = k := by rw [← add_assoc,involution (F:=F),zero_add]
  simp only [difference,branch,Equiv.coe_addLeft,h]

variable (D : Design F V)

/-- Shift comparison for the two merged measurements and their translation parities (eq:fourier). -/
theorem fourier :
    Real.sqrt ((U V).E (fun j => ∑ r, N₂ (basisL L S v j - branch L R S v P j r))) ≤
      budget D P L R S v := by
  rw [← relabel]
  exact uniform D P L R S v

#print axioms restore_array
#print axioms fourier
end MIPStar.GapFormal.ScalePrice.Tile
