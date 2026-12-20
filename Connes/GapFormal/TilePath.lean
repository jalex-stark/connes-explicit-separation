import Connes.GapFormal.TileLower
import Connes.GapFormal.TileTwo

/-! costfree.tex eq:fourier. All seven comparisons on the same vector. -/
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

variable (D : Design F V) (P : Pairing F V)
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

open Real
/-- Weighted sum of seven root disagreement costs (eq:fourier). -/
def payment (x y : ℝ) :=
  bill 0
    ((x : ℝ) * sqrt (e12 L R S v))
    ((y : ℝ) * sqrt (e32 D P L R S v))
    ((y : ℝ) * sqrt (e31 D P L R S v))
    ((y : ℝ) * sqrt (e33 D P L R S v))
    ((x : ℝ) * sqrt (e13 L R S v))
    ((x : ℝ) * sqrt (e23 L R S v))
    ((x : ℝ) * sqrt (e21 L R S v))

/-- Apply the full square path estimate with both mask corrections (eq:fourier). -/
theorem seven :
    sqrt retained * sqrt (S.cubeMean (grid P L R) P.twist v unif) ≤
      payment D P L R S v (sqrt p₁) (sqrt p₃) := by
  have h (z : Tape F V) := S.path (t D z) (mask D P L R z) v v
  refine (restore D P L R S v).trans ?_
  refine (rms_mono law.pos (fun _ => chord_nn _ _) h).trans ?_
  refine (rms_bill law.pos _ _ _ _ _ _ _ _).trans ?_
  refine bill_mono ?_ (step12 D P L R S v)
    (step32 D P L R S v)
    (step31 D P L R S v)
    (step33 D P L R S v)
    (step13 D P L R S v)
    (step23 D P L R S v)
    (step21 D P L R S v)
  rw [rms_const law.total _ (chord_nn v v)]
  simp [chord,BridgeJoin.sq]

#print axioms seven
end MIPStar.GapFormal.ScalePrice.Tile
