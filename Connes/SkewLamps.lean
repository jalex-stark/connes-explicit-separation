module

public import Connes.SkewGap

@[expose] public section
/-! SKEW §5. The same tuple of five lamps occurs
with or without the exact rotation between the first three. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ConnesSeven ThomGame.Analysis Weighted Residue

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

theorem six_weak {B : Six d} (g : B.Strong δ) :
    FiniteMatrixWeakGap B.powers (1/200) ((2^13*δ)^2) := by
  have ab : Clean δ B.a B.b := ⟨g.oa,g.ob,Or.inl ⟨g.na,g.nb⟩⟩
  have bc : Clean δ B.b B.c := ⟨g.ob,g.oc,Or.inl ⟨g.bb,g.bc⟩⟩
  have ca : Clean δ B.c B.a := ⟨g.oc,g.oa,Or.inl ⟨g.cc,g.ca⟩⟩
  have h := representatives ab bc (ca.close g.oa.pos) g.ra g.rb g.cycle g.cd
  exact gap B.H B.powers (SixGap.markov_powers B) (SixGap.orders g) h
    (flat_end (a := B.a) (b := B.b) g.cycle g.cd)

#print axioms base_weak
#print axioms six_weak
end MIPStar.Connes.Skew
