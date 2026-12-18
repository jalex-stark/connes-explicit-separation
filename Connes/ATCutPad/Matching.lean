module

public import Connes.RaceMatch.Recover
public import Connes.ATCutPad.Prepare

@[expose] public section
/-! Apply a larger common pad after the RaceMatch model. -/
namespace MIPStar.Connes.ATCutPad
open Matrix ThomGame.Analysis Crown Terminal Finset
open RatioMatch (window ratio budget price_le times cancel pos sq_ratio)
open HighClip (Fits)
open RaceMatch (Data normalized model smooth recover)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

variable {r : Plan} {u β : ℝ} {d : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem from_stacked (hr : Data r g) (hf : Fits r.p (9*r.γ) r.e u)
    (hp : Admissible r.p) (C : HalfStack.Stacked U r.γ r.Y g (FullCap.price d m r.b) n m)
    (hu : Thermal.Ready U β) (hb : β ≤ r.β) :
    ∃ A, Regular r.p (fun i => pad d (U i)) A := by
  letI := C.dim_nonzero
  have hs := normalized hr C hu hb
  let S := C.strong
  letI := S.pos
  obtain ⟨M⟩ := model hr C.dim_le S.partition S.nonzero (smooth hr S hs)
  obtain ⟨H⟩ := recover hr hp.error S C.dim_le hs M
  have hfac : 2 ≤ r.p.factor := hr.factor.symm ▸ (by norm_num : (2:ℝ) ≤ 256)
  apply transfer hp hfac hf H hr.ep (T:=C.R.T)
  · rw [Stack.repeat_energy]
    exact C.R.column_energy.trans (C.sum_energy.trans hr.length)
  rw [C.R.gram]
  exact C.coverage

end
end MIPStar.Connes.ATCutPad
