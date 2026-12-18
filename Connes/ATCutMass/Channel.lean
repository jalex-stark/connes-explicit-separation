module

public import Connes.ATCutCost.Channel
public import Connes.ATCutMass.Advance

@[expose] public section
/-!
# ATCutCost.Assemble with the stronger seed

The prefix always has seven standard stages including the launch.
The final occupied column uses just one more forward application,
regardless of the length of the broad path.
-/
namespace MIPStar.Connes.ATCutMass
open ThomGame.Analysis Ramp
open Refine (Channel)
open HalfStack (Stacked)
open SplitGap (before)
open BroadClip (Tail PairBound finish)
open ProbeWindow (Repels)
open ATCutCost (stacked Fits Contractive channel)

variable {d h n : ℕ} [NeZero d] [NeZero h] {γ β ν ρ α Y b g η K : ℝ}

def Targets (γ β ν ρ α Y b g K : ℝ) : Prop :=
  0 < γ ∧ 21*γ < 1 ∧ 0 < β ∧ 0 < b ∧ 0 < α ∧ α ≤ γ ∧
    ∃ M e C N C' m u z k A D,
      Path γ β ν ρ 6 M e C ∧ Tail γ β K M e C N Y C' m u z k A ∧
      C' ≤ missing 7*γ ∧ C' ≤ 9*α ∧
      0 ≤ D ∧ 4*(M+N) ≤ D^2 ∧ Fits D g ∧
      4*Y+2^33*(γ⁻¹*β^2) ≤ 4*(4*b)

theorem prepared {U : Fin h → UnitaryMatrix d} {c : Channel U β}
    (f : Pulse.Profile c) (hcF : Contractive c) (l : PairBound c K) (hK : 0 ≤ K)
    (s : Aperture.Seed c n γ 3) (t : Repels s)
    (w : Reserve s ν ρ) (z : Targets γ β ν ρ α Y b g K) :
    ∃ m, Nonempty (Stacked U α Y (g/256) (FullCap.price d m b) n m) := by
  obtain ⟨hg,hc,hβ,hb,ha,ha',M,e,C,N,C',m,u,z,k,A,D,p,q,hC,hA,hd,hm,hf,hcost⟩ := z
  obtain ⟨r⟩ := stages f s w hg p
  obtain ⟨r'⟩ := finish f l hK r hg q
  let h := r'.done hC
  exact stacked (h.column hg) f hcF hg hc hβ hb le_rfl hf (before c h hg hd hm) t le_rfl hcost
    ha ha' (r'.coverage.trans hA)

theorem conditioned {x : ℝ} (U : Fin h → UnitaryMatrix d) (w : Heat.Paired U x)
    (hb : x ≤ β)
    (q : ∀ {c : Channel U β}, Pulse.Profile c → PairBound c (2^26) → Approved (Layered.dilute U) η ρ)
    (sch : Schedule γ β ν η ρ) (z : Targets γ β ν ρ α Y b g (2^26)) :
    ∃ n m, Nonempty (Stacked U α Y (g/256) (FullCap.price d m b) n m) := by
  obtain ⟨c,f,hc,j⟩ := channel w hb
  obtain ⟨n,s,t,r⟩ := seed f (q f j) sch
  exact ⟨n,prepared f hc j (by norm_num) s t r z⟩

end MIPStar.Connes.ATCutMass
