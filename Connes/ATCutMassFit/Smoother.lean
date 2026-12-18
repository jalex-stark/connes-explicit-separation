module

public import Connes.ATCutMassFit.Final

@[expose] public section
/-!
# Uniform smoothing at one tolerance

Apply the very same two-channel theorem on the original dimension
and on the common identity extension. This requires no second rate
conversion. For the six-unitary relation only strong unsigned inputs
are sent to the smoother.
-/
namespace MIPStar.Connes.ATCutMassFit
open Crown Weighted ThomGame.Analysis

def BasePair (δ β : ℝ) : Prop :=
  ∀ {d : ℕ} [NeZero d] {B : Base d}, B.Inputs δ →
    Heat.Paired B.H β ∧ Heat.Paired B.G β

def SixPair (δ β : ℝ) : Prop :=
  ∀ {d : ℕ} [NeZero d] {B : Weighted.Six d}, B.Strong δ →
    Heat.Paired B.H β ∧ Heat.Paired B.G β

theorem loosen {d h : ℕ} {U : Fin h → UnitaryMatrix d} {α β : ℝ}
    (p : Heat.Paired U α) (le : α ≤ β) : Heat.Paired U β := by
  obtain ⟨F,h,t,c,k⟩ := p
  exact ⟨F,h,t,Refine.loosen c le,k⟩

variable {δ η β : ℝ}

theorem smoothSix (s : SixPair δ β) (hd : 128*δ ≤ β) (hb : β ≤ tiny 60)
    (hz : η ≤ tiny 15) {d : ℕ} [NeZero d] {B : Weighted.Six d} (g : B.Inputs δ η) : False := by
  obtain ⟨q,r⟩ := s g.toUnsigned.toStrong
  obtain ⟨h,k⟩ := s (ATCutPad.Independent.pad_unsigned g.toUnsigned).toStrong
  exact pairedSix g (loosen q hb) (loosen r hb) h.ready k.ready hd hb hz

theorem six44 (s : SixPair (tiny 104) (tiny 60)) {d : ℕ} [NeZero d] {B : Weighted.Six d}
    (g : B.Inputs (tiny 104) (tiny 15)) : False :=
  smoothSix s (by norm_num [tiny]) le_rfl le_rfl g

end MIPStar.Connes.ATCutMassFit
