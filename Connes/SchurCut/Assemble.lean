module

public import Connes.SplitGap.Stacked
public import Connes.SingleVar.Scale
public import Connes.JointTest.Seed
public import Connes.CommonCut.Reserve
public import Connes.TallGap.Stacked
public import Connes.Pulse.Pair
public import Connes.RootFlux.Energy
public import Connes.SchurCut.Advance

@[expose] public section
/-! A common-cut stack for arbitrary paired channels. All numerical
parameters are separated from the construction of the smoother. -/
namespace MIPStar.Connes.SchurCut
open ThomGame.Analysis Ramp
open Refine (Channel)
open HalfStack (Stacked)
open SplitGap (Fits before stacked)
variable {d h n : ℕ} [NeZero d] [NeZero h] {γ β ν ρ α Y b g η : ℝ}

def Targets (γ β ν ρ α Y b g : ℝ) : Prop :=
  0 < γ ∧ 21*γ < 1 ∧ 0 < β ∧ 0 < b ∧ 0 < α ∧ α ≤ γ ∧
    ∃ M e C D, Path γ β ν ρ 7 M e C ∧ C ≤ missing 7*γ ∧ C ≤ 9*α ∧
      0 ≤ D ∧ 4*M ≤ D^2 ∧ Fits D g ∧ e ≤ Y ∧
      4*e+2^38*(γ⁻¹*β^2) ≤ 4*(4*b)

theorem prepared {U : Fin h → UnitaryMatrix d} {c : Channel U β}
    (f : Pulse.Profile c) (s : Aperture.Seed c n γ 3) (t : JointTest.Repels s)
    (w : Reserve s ν ρ) (z : Targets γ β ν ρ α Y b g) :
    ∃ m, Nonempty (Stacked U α Y (g/256) (FullCap.price d m b) n m) := by
  obtain ⟨hg,hc,hβ,hb,ha,ha',M,e,C,D,p,hC,hA,hd,hm,hf,he,hcost⟩ := z
  obtain ⟨r⟩ := stages f s w hg p
  let h := r.done hC
  exact stacked (h.column hg) f hg hc hβ hb le_rfl hf (before c h hg hd hm) t he hcost
    ha ha' (r.coverage.trans hA)

theorem conditioned (U : Fin h → UnitaryMatrix d) {x : ℝ} (w : Thermal.Paired U x)
    (hb : x ≤ β)
    (q : ∀ {c : Channel U β}, Pulse.Profile c → JointTest.Approved (Layered.dilute U) η ρ)
    (sch : Schedule γ β ν η ρ) (z : Targets γ β ν ρ α Y b g) :
    ∃ n m, Nonempty (Stacked U α Y (g/256) (FullCap.price d m b) n m) := by
  obtain ⟨c,f⟩ := Pulse.channel w hb
  obtain ⟨n,s,t,r⟩ := seed f (q f) sch
  exact ⟨n,prepared f s t r z⟩

end MIPStar.Connes.SchurCut
