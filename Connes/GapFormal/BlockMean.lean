import Connes.GapFormal.RampNorm

/-! costramp.tex eq:rampdist and costenergy.tex eq:varD. Variance under
a finite law in the Hilbert-Schmidt norm. -/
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

namespace Block
open BridgeLift
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

variable (p : Draw A) (T : A → Op ι)

omit [DecidableEq ι] [Fintype ι] in
/-- Flattening commutes with matrix expectation (eq:rampdist). -/
lemma flat_mix : flat (mix p.w T) = p.mean (fun i => flat (T i)) := by
  ext i
  simp only [mix,Draw.mean,flat,Matrix.sum_apply,Matrix.smul_apply,
    Finset.sum_apply,Pi.smul_apply]

/-- Variance in squared Frobenius norm (eq:rampdist). -/
def varM := p.E (fun i => sqF (T i)) - sqF (mix p.w T)

omit [DecidableEq ι] in
/-- Matrix variance equals vector variance after flattening (eq:rampdist). -/
lemma var_flat : varM p T = var p (fun i => flat (T i)) := by
  simp only [varM,var,flat_sq,← flat_mix]

omit [DecidableEq ι] in
/-- Matrix variance is nonnegative (eq:rampdist). -/
lemma mpos : 0 ≤ varM p T := (var_flat p T).symm ▸ var_nn _ _

omit [DecidableEq ι] in
/-- Two independent copies have expected squared distance twice the variance (eq:rampdist). -/
lemma two_draws :
    p.E (fun i => p.E fun j => sqF (T i - T j)) = 2*varM p T := by
  have d (i j : A) : sqF (T i-T j) = N₂ (flat (T i)-flat (T j)) :=
    (flat_sq (T i-T j)).symm
  simp_rw [d,sq_sub,Draw.sub,Draw.add,Draw.scale,Draw.const,
    ← Draw.mean_ip,← Draw.ip_mean,ip_self,var_flat,var]
  ring

omit [DecidableEq ι] in
/-- Mean squared distance from the matrix mean equals variance (eq:rampdist). -/
lemma centered : p.E (fun i => sqF (T i - mix p.w T)) = varM p T := by
  rw [var_flat]
  have d (i : A) : sqF (T i-mix p.w T) = N₂ (flat (T i)-flat (mix p.w T)) :=
    (flat_sq _).symm
  simp_rw [d,flat_mix]
  change p.spread (fun i => flat (T i)) (p.mean (fun i => flat (T i))) = _
  rw [var_spread,sub_self,show N₂ (0 : ι × ι → ℂ) = 0 by simp [BridgeJoin.sq],add_zero]

/-- Off-diagonal energy of the mean is bounded by the mean energy (eq:rampdist). -/
lemma off_mean (P : Projectors B ι) :
    sqF (off P (mix p.w T)) ≤ p.E (fun i => sqF (off P (T i))) := by
  rw [off,pinch_mix,← m_sub]
  exact sub_nonneg.mp (mpos p (fun i => off P (T i)))

#print axioms two_draws
#print axioms centered
#print axioms off_mean
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
