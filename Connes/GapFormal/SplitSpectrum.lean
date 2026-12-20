import Connes.GapFormal.SpectralMap

/-! Dinur/paper/costgrove.tex eq:larger. Split the functional
calculus by P and the fallback. Neither effect has to be projective. -/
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

/-- The fallback selects the value of a spectral function at one half (eq:larger). -/
lemma t0_fc (g : ℝ → ℝ) : m.T₀*fc m.Z_pos g = g (1/2) • m.T₀ :=
  fc_point _ _ m.fallback_action

/-- The same evaluation holds with the fallback on the right (eq:larger). -/
lemma fc_t0 (g : ℝ → ℝ) : fc m.Z_pos g*m.T₀ = g (1/2) • m.T₀ := by
  have e := congrArg Matrix.conjTranspose (m.t0_fc g)
  simpa only [conjTranspose_mul,fc_herm,m.t0_pos.posSemidef.isHermitian.eq,
    conjTranspose_smul,star_trivial] using e

/-- The full label effect commutes with functions of the dual (eq:larger). -/
lemma p_comm (g : ℝ → ℝ) : Commute m.P (fc m.Z_pos g) :=
  (Commute.one_left _).sub_left ((m.t0_fc g).trans (m.fc_t0 g).symm)

/-- Restrict a spectral function of the dual by the label effect (eq:larger). -/
def part (g : ℝ → ℝ) := m.P * fc m.Z_pos g

/-- Split a spectral function into its fallback and label parts (eq:larger). -/
lemma decomp (g : ℝ → ℝ) : g (1/2) • m.T₀ + m.part g = fc m.Z_pos g := by
  rw [part,P,Matrix.sub_mul,Matrix.one_mul,m.t0_fc,add_sub_cancel]

/-- The label part preserves order on the dual spectrum (eq:larger). -/
lemma part_le {g k : ℝ → ℝ} (e : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 → g z ≤ k z) :
    m.part g ≤ m.part k := by
  have h := ((m.p_comm k).sub_right (m.p_comm g)).mul_nonneg m.P_pos
    (sub_nonneg.mpr (fc_le _ fun i => e _ (m.eigen_lower i) (m.eigen_upper i)))
  rw [Matrix.mul_sub] at h
  exact sub_nonneg.mp h

/-- The label part of the dual square is success (eq:larger). -/
lemma part_good : m.part (id^2) = m.good := by
  have c : Commute m.P m.Z := by simpa only [fc_id] using m.p_comm id
  rw [part,map_pow,fc_id,pow_two,← Matrix.mul_assoc,c.eq,m.good_eq]

/-- Express the cubic success correction using the label part (eq:larger). -/
lemma part_H : m.part (id^2 * (1-id)) = m.good * m.H := by
  rw [← part_good,part,part,map_mul,map_sub,map_one,fc_id,← Matrix.mul_assoc]
  rfl

end Player
#print axioms Player.part_le
#print axioms Player.part_good
end Grove
end MIPStar.GapFormal.ScalePrice
