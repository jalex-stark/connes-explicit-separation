module

public import Connes.HighStart.Path
public import Connes.ATCutCost.Amount
public import Connes.FullCap.Cap

@[expose] public section
/-! The construction of TallGap.stacked with improved coverage α.
The physical row bound is only weakened, so all charges still use γ. -/
namespace MIPStar.Connes.ATCutCost
open TallGap (dimension)
open SplitGap (Before)
open FullCap (price price_pos capped)
open ThomGame.Analysis Matrix Finset
open HalfStack (Stacked covered upper threshold_coverage)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e b Y D g α : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable [NeZero d] (r : HalfStack.Stage s j a e)

theorem stacked [NeZero h] (w : Pulse.Profile c) (hd : Contractive c) (hg : 0 < γ) (hc : 21*γ < 1)
    (hβ : 0 < β) (hb : 0 < b) (hj : j ≤ 7) (f : Fits D g)
    (hnear : Before c j D r.P r.back) (t : ProbeWindow.Repels s) (he : e ≤ Y)
    (hcost : 4*e+2^33*(γ⁻¹*β^2) ≤ 4*(4*b))
    (ha : 0 < α) (ha' : α ≤ γ)
    (hdef : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, r.P i)⁺).re ≤ 9*α) :
    ∃ m, Nonempty (Stacked U α Y (g/256) (price d m b) n m) := by
  obtain ⟨m,⟨C⟩⟩ := Stack.build U r.proj
  have hl := dimension r hg hj C
  have hm := (mul_pos (sub_pos.mpr hc) (Nat.cast_pos.mpr (NeZero.pos d))).trans_le hl
  letI : NeZero m := ⟨(Nat.cast_pos.mp hm).ne'⟩
  have hn : n ≠ 0 := by
    rintro rfl
    have hz := C.size
    simp at hz
    exact NeZero.ne m hz
  letI : NeZero n := ⟨hn⟩
  obtain ⟨p⟩ := tuned w hd hβ
  have hac : Charge.Aggregate C.E C.v (g/2) (4*(4*price d m b)) := by
    intro I inst i X hx hw
    exact aggregate p r C hj f hnear t hg hcost i X hx hw
  obtain ⟨W⟩ := capped hac (mul_pos (by norm_num) (price_pos hb)) (by linarith only [f.small])
    C.projection C.sum_one
  obtain ⟨S⟩ := Quota.combine W (by linarith only [f.pos])
    C.projection C.orthogonal C.sum_one C.reducing
  rw [show g/2/128 = g/256 by ring] at S
  have hu := upper r hj
  exact ⟨m,⟨r.P,r.proj,hu,r.energy.trans he,hdef,
    (r.row hj hg).trans (smul_le_smul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le ha ha') zero_le_one),
    C,C.size.le.trans hu,inferInstance,S⟩⟩

end MIPStar.Connes.ATCutCost
