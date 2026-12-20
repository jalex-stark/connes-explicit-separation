import Connes.GapFormal.RawMotion
import Connes.GapFormal.RawFixed

/-! costenergy.tex. Supply the ramp motion bound for the first-game scanner. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

open Block Ramp
namespace Probe
variable [DecidableEq F] {s : Slots e L T} {M : Instruments F ι} (p : Probe s M B)
local notation "S₁" => (scan e M)
variable {H : Op ι} (a : 0 ≤ H)

/-- Verify the raw coefficients after absorbing the repeated variance term (sec:energy). -/
lemma absorb {X E D : ℝ} (p : 0 ≤ X) (r : 0 ≤ D)
    (l : √X ≤ √(err*E) + √(rep*(X+Block.blend*D))) :
    √X ≤ margin (√D) (√E) := by
  have a : 0 ≤ rep := by norm_num [rep]
  have b : 0 ≤ Block.blend := by norm_num [Block.blend]
  have v : √rep ≤ 2/1000 := by rw [sqrt_le_iff]; norm_num [rep]
  have w : √err ≤ 43/1000 := by rw [sqrt_le_iff]; norm_num [err]
  have z : √Block.blend ≤ 719363/1000000 := by rw [sqrt_le_iff]; norm_num [Block.blend]
  rw [sqrt_mul (by norm_num [err] : 0 ≤ err),sqrt_mul a] at l
  have m := Prompt.root_sum p (mul_nonneg b r)
  rw [sqrt_mul b] at m
  have f := mul_le_mul_of_nonneg_right v (sqrt_nonneg (X+Block.blend*D))
  have g := mul_le_mul_of_nonneg_right w (sqrt_nonneg E)
  have k := mul_le_mul_of_nonneg_right z (sqrt_nonneg D)
  unfold margin
  linarith only [l,m,f,g,k,sqrt_nonneg E,sqrt_nonneg D]

include p in
/-- Pay for raw line variation by the raw collision rate times energy (sec:energy). -/
lemma energy_line (Q : Grid) (k : Fits Q (Ramp.spectra S₁ a)) :
    Q.normInt (fun u => s.lineVar (Prompt.readings S₁ a u)) ≤ err * energy S₁ H := by
  rw [energy_off S₁ a.posSemidef.isHermitian.eq]
  rw [show (S₁).lines = e.lines from rfl,
    s.incidence (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale]
  unfold Slots.lineVar Prompt.readings
  rw [Grid.norm_draw]
  apply (Lns).mono
  intro w
  simp only [p.observed]
  apply Cut.cut_bound (p.Q w) (Par) (p.read w) H a Q (p.collision w)
  intro i j
  rw [← p.observed,← p.observed]
  exact paired_scan S₁ a k _ _ _ _

/-- Integrate the between-point estimate for the ramp (sec:energy). -/
lemma ramp_move (Q : Grid) :
    √(Q.normInt (betweenPt S₁ a)) ≤
      √(Q.normInt (fun u => s.lineVar (Prompt.readings S₁ a u))) +
      √(rep * (Q.normInt (betweenPt S₁ a) + Q.normInt (withinPt S₁ a))) := by
  rw [← Grid.norm_add,← Grid.norm_mul]
  exact Q.lift (fun u => s.matrix (Prompt.readings S₁ a u))
    (fun _ => (Lns).nn fun _ => mpos _ _) (fun _ => mul_nonneg (by norm_num [rep])
      (add_nonneg (Block.between_nn S₁ a _) (Block.within_nn S₁ a _)))

include p in
/-- The raw measurements meet the required ramp movement bound (sec:energy). -/
theorem moves : Moves S₁ := by
  intro H a Q k
  apply absorb (Q.norm_nn (Block.between_nn S₁ a)) (Block.D_pos S₁ a)
  exact (ramp_move (s:=s) a Q).trans
    (add_le_add (sqrt_le_sqrt (p.energy_line a Q k)) (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (within_cap S₁ a k))
        (by norm_num [rep]))))

#print axioms moves
end Probe
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
