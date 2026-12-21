import Connes.SkewLamps
import Deprecated.Connes.FiveSharp.Final
import Deprecated.Connes.SixGap.Powers

/-! Declarations formerly in `Connes.SkewLamps` that no main theorem uses. -/

/-! SKEW §5. The same tuple of five lamps occurs
with or without the exact rotation between the first three. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ConnesSeven AltPort Weighted Residue

variable {d : ℕ} [NeZero d] {δ : ℝ}

theorem base_weak {B : Base d} (g : B.Inputs δ) :
    FiniteMatrixWeakGap B.powers (1/200) ((2^13*δ)^2) := by
  have ab : Clean δ B.a B.b := ⟨g.order,g.orders 1,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ab.conj B.y
  have za : Near δ (ad B.y B.c) B.a := Near.ad_inv.mpr (B.back g.za)
  have ca : Residue.Close δ δ B.c B.a :=
    ⟨_,_,bc.conj B.y,(Near.refl _).mono g.pos,za.symm⟩
  have h := representatives ab bc ca g.ra g.rb g.cycle g.cd
  exact gap B.H B.powers (Base.markov_powers B) g.orders h
    (flat_end (a := B.a) (b := B.b) g.cycle g.cd)

end MIPStar.Connes.Skew
