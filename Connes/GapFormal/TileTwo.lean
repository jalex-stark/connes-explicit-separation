import Connes.GapFormal.TileExchange

/-! costincidence.tex. Restore two independent uniform masks in the right order. -/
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

/-- Product of the two retained mask fractions (sec:incidence). -/
def retained : ℝ := 11/27*(57/100)

/-- Compare the independent uniform cost with the actual two-mask law (sec:incidence). -/
theorem two (G : Grid Label V V A B) :
    retained*S.cubeMean G P.twist v unif ≤
      law.E (fun z => cost P S v G (left D P z) (right D P z)) := by
  let f := cost P S v G
  have a : 57/100*S.cubeMean G P.twist v unif ≤
      D.right.E (fun y => (U V).E (fun x => f x y)) := by
    change 57/100*(U V).E (fun y => (U V).E (fun x => f x y)) ≤ _
    rw [Draw.flip,Draw.flip D.right,← Draw.scale]
    exact Draw.mono _ fun x => change_w D P S v G x
  rw [retained,mul_assoc,sample]
  refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 11/27)).trans ?_
  simp only [Design.right,Draw.bind_E,Draw.map_E]
  rw [← Draw.scale]
  refine Draw.mono _ fun j => ?_
  rw [← Draw.scale]
  exact Draw.mono _ fun a => change_u D P S v G j a (D.w j a.val)

/-- Recover the uniform root mean square bound from the path endpoints (sec:incidence). -/
lemma restore :
    Real.sqrt retained * Real.sqrt (S.cubeMean (grid P L R) P.twist v unif) ≤
      rms law.w (fun z => S.endpoint v (mask D P L R z)) := by
  rw [← Real.sqrt_mul (by norm_num [retained] : 0 ≤ retained)]
  exact Real.sqrt_le_sqrt (two D P S v (grid P L R))

#print axioms two
#print axioms restore
end MIPStar.GapFormal.ScalePrice.Tile
