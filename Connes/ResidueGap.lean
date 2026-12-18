module

public import Connes.ResiduePairs
public import Connes.FiveSharp.Five
public import Connes.SixGap.Powers

@[expose] public section
/-! RESIDUE §3. The same weak gap for dependent and independent lamps. -/
namespace MIPStar.Connes.Residue
open Crown Crown.Grid ConnesSeven ThomGame.Analysis Weighted

variable {d : ℕ} [NeZero d] {δ : ℝ}

theorem six_weak {B : Six d} (g : B.Strong δ) :
    FiniteMatrixWeakGap B.powers (1/200) (2^37 * δ^2) := by
  have ab : Clean δ B.a B.b := ⟨g.oa,g.ob,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ⟨g.ob,g.oc,Or.inl ⟨g.bb,g.bc⟩⟩
  have ca : Clean δ B.c B.a := ⟨g.oc,g.oa,Or.inl ⟨g.cc,g.ca⟩⟩
  have h := representatives ab bc (ca.close g.oa.pos) g.ra g.rb g.cycle g.cd
  intro X hx
  have w := SixGap.pointwise B X (fun i j => (h i j).shift hx)
  linarith only [w,sq_nonneg δ]

#print axioms six_weak
end MIPStar.Connes.Residue
