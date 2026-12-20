import Connes.GapFormal.FolioLast

/-! costfree.tex. Reading a computational label of the first seed register. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Bell
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (p : Pairing F V)

variable {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    (f : V → Q) (L : Q → V →ₗ[F] V)

/-- Diagonal projection onto one readout of the first register (sec:freegame). -/
def band (q : Q) : Op (V × V) :=
  diagonal (fun i => if f i.1 = q then 1 else 0)

omit [AddCommGroup V] [Fintype V] [Fintype Q] in
/-- A computational readout projector is Hermitian (sec:freegame). -/
lemma band_star (q : Q) : (band f q)ᴴ = band f q := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases k : f i.1 = q <;> simp [band,k]
  simp [band,h,Ne.symm h]

omit [AddCommGroup V] [Fintype V] in
/-- The readout projectors sum to the identity (sec:freegame). -/
lemma band_sum : ∑ q, band f q = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [Matrix.sum_apply,band]
  simp [Matrix.sum_apply,band,e]

omit [AddCommGroup V] [Fintype Q] in
/-- Each readout projector is idempotent (sec:freegame). -/
lemma band_sq (q : Q) : band f q * band f q = band f q := by
  rw [band,diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [AddCommGroup V] [Fintype Q] [Fintype W] in
/-- A coarser readout fixes the corresponding finer projector (sec:freegame). -/
lemma band_restrict (g : Q → W) (q : Q) :
    band (fun s => g (f s)) (g q) * band f q = band f q := by
  rw [band,band,diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases e : f i.1 = q <;> simp [e]

omit [AddCommGroup V] [Fintype Q] in
/-- Distinct readout projectors have zero product (sec:freegame). -/
lemma band_zero {q q' : Q} (h : q ≠ q') :
    band f q * band f q' = 0 := by
  ext i j
  rw [band,band,diagonal_mul,diagonal_apply]
  by_cases e : f i.1 = q <;> simp [e,h]

#print axioms band_star
#print axioms band_sum
#print axioms band_sq
#print axioms band_restrict
#print axioms band_zero
end MIPStar.GapFormal.ScalePrice.Bell
