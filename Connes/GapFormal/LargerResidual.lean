import Connes.GapFormal.SplitSpectrum

/-! Dinur/paper/costgrove.tex eq:larger. Residual W and its
complement N on the same local space as the physical measurement. -/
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

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

/-- Apply the larger retention branch on the label part (eq:larger). -/
def N := m.part retention
/-- Residual complementary to the retained effect (eq:larger). -/
def W := 1-m.N

/-- The constant one gives the full label effect (eq:larger). -/
lemma part_one : m.part 1 = m.P := by rw [part,map_one,Matrix.mul_one]
/-- The label part preserves subtraction (eq:larger). -/
lemma part_sub (g k : ℝ → ℝ) : m.part (g-k) = m.part g - m.part k := by
  rw [part,part,part,map_sub,Matrix.mul_sub]
/-- The label part preserves addition (eq:larger). -/
lemma part_add (g k : ℝ → ℝ) : m.part (g+k) = m.part g + m.part k := by
  rw [part,part,part,map_add,Matrix.mul_add]
/-- The label part respects real scaling (eq:larger). -/
lemma part_scale (r : ℝ) (g : ℝ → ℝ) : m.part (r • g) = r • m.part g := by
  rw [part,part,map_smul,Matrix.mul_smul]

/-- Retention dominates physical success (eq:larger). -/
lemma good_N : m.good ≤ m.N := by
  rw [← m.part_good]
  exact m.part_le fun _ h k => retain_lower h k

/-- Retention is bounded by the total label effect (eq:larger). -/
lemma N_P : m.N ≤ m.P := by
  rw [← m.part_one]
  exact m.part_le fun _ h k => (retain_cap h k).trans k

/-- Retention is positive (eq:larger). -/
lemma N_pos : 0 ≤ m.N := m.good_pos.trans m.good_N
/-- The residual dominates the fallback (eq:larger). -/
lemma t0_W : m.T₀ ≤ m.W := by
  have e := sub_le_sub_left m.N_P 1
  rwa [P,sub_sub_cancel] at e

/-- The residual is positive (eq:larger). -/
lemma W_pos : 0 ≤ m.W := m.t0_pos.trans m.t0_W
/-- The residual is bounded by physical failure (eq:larger). -/
lemma W_failure : m.W ≤ m.failure := sub_le_sub_left m.good_N _
/-- The residual is at most the identity (eq:larger). -/
lemma W_le : m.W ≤ 1 := sub_le_self _ m.N_pos

/-- The squared label part is bounded by the label part of the square (eq:larger). -/
lemma part_square (g : ℝ → ℝ) : (m.part g)^2 ≤ m.part (g^2) := by
  have hp := sq_contr m.P_pos m.P_le
  have h := (((m.p_comm g).symm.pow_left 2).symm.sub_left
    ((m.p_comm g).pow_left 2 |>.pow_right 2)).mul_nonneg
    (sub_nonneg.mpr hp) (Channel.sq_pos (fc_herm m.Z_pos g))
  rw [Matrix.sub_mul,sub_nonneg] at h
  rw [part,part,map_pow,(m.p_comm g).mul_pow]
  exact h

/-- Squared retention is bounded by physical success (eq:larger). -/
theorem N_square : m.N^2 ≤ m.good := by
  rw [← m.part_good]
  refine (m.part_square _).trans (m.part_le fun z l u => ?_)
  exact pow_le_pow_left₀ ((sq_nonneg _).trans (retain_lower l u)) (retain_cap l u) 2

end Player
#print axioms Player.W_failure
#print axioms Player.N_square
end Grove
end MIPStar.GapFormal.ScalePrice
