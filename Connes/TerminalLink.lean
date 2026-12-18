module

public import Connes.TerminalWindow
public import Connes.Refine.Recover
public import Connes.GyzInterface
public import Connes.Stack.Column
public import Connes.Remedy.Weak
public import Connes.Stack.Edit

@[expose] public section
/-! TERMINAL §7. Keep the original coefficient when returning from
the corrected tuple to the unedited compression. -/
namespace MIPStar.Connes.Terminal

open ThomGame.Analysis Crown
open Refine (unit_bound)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

structure Link (p : Profile) (w : Window) (b o : ℝ) : Prop where
  cap : p.factor ≤ 1024
  output : o^2 + 4*b ≤ 2*w.root^2
  distance : 2*(w.buffer + w.total*w.root + w.mixed) ≤ p.error
  energy : 6*(2*(w.mixed/w.total) + 2*w.mixed^2) ≤ p.error^2

theorem thermal_link : Link thermal basicWindow (tiny 243) (tiny 122) := by
  constructor <;> norm_num [thermal,Window.total_cast,basicWindow,tiny]

variable {m h : ℕ} {p : Profile} {w : Window} {b o : ℝ}
    {v : Fin h → UnitaryMatrix m} {D : StarSubalgebra ℂ (CMatrix m)}

def Normal (p : Profile) (w : Window) (o : ℝ) (v : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X - Y) ≤ p.factor * Real.sqrt (matrixCoordinateEnergy v X) + w.buffer ∧
    Real.sqrt (matrixCoordinateEnergy v Y) ≤ o

variable (hw : w.Valid) (l : Link p w b o)
    (S : Remedy.Strong v w.gap b)
include hw l

theorem after {Y : CMatrix m} (hy : matrixOpNorm Y ≤ 1)
    (he : Real.sqrt (matrixCoordinateEnergy v Y) ≤ o) :
    Real.sqrt (matrixCoordinateEnergy S.W Y) ≤ w.root := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨hw.root,by linarith only [(Real.sqrt_le_iff.mp he).2,S.upper Y hy,l.output]⟩

theorem distance [NeZero m] (hs : Normal p w o v)
    (hf : matrixMixedNorm (heat S.W w.total - matrixTraceProjection D) ≤ w.mixed)
    (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧
      hsNorm (X-Z) ≤ p.factor * Real.sqrt (matrixCoordinateEnergy v X) + p.error/2 := by
  letI := S.pos
  obtain ⟨Y,hy,hq,he⟩ := hs X hx
  refine ⟨matrixTraceProjection D Y,matrixTraceProjection_mem D _,
    (matrixTraceProjection_matrixOpNorm_le D _).trans hy,?_⟩
  have hu := unit_bound hf hy
  have ht := (finiteUCP_matrixPower_displacement S.W w.total Y).trans
    (mul_le_mul_of_nonneg_left (after hw l S hy he) (Nat.cast_nonneg _))
  apply (triangle X Y _).trans
  apply (add_le_add hq ((triangle Y (heat S.W w.total Y) _).trans (add_le_add ht hu))).trans
  linarith only [l.distance]

#print axioms thermal_link
#print axioms distance
end
end MIPStar.Connes.Terminal
