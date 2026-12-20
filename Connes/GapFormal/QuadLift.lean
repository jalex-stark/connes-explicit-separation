import Connes.GapFormal.QuadBessel

/-! costpower.tex eq:quadratic. One common dilation for all outside positions. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {O I X ι : Type} [Fintype O] [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype ι] [DecidableEq ι] {p : Draw I} {z : O → I → X}
local notation "UX" => Draw.uniform X

namespace Letters
variable (h : Letters p z) (S : I → Op ι)


variable {A : Type} [Fintype A] (e : O → I → A → Op ι)

/-- Conditional projective measurements, with all their changes charged once (eq:quadratic). -/
structure Lifted where
  n : ℕ
  W : Matrix (Fin n) ι ℂ
  V : O → X → Matrix (Fin n) ι ℂ
  P : O → X → Projectors A (Fin n)
  mean : ∀ a, mix (UX).w (fun x => gram (V a x)) = mix p.w S
  ref : ∀ a x b, (V a x)ᴴ * (P a x).E b * V a x =
    mix (h.given a x).w (fun i => e a i b)
  change : (∑ a, mix (UX).w (fun x => gram (V a x - W))) ≤ 1 - mix p.w S

/-- Dilate all outside positions using one common auxiliary space (eq:quadratic). -/
theorem lift [Nonempty A] (s : ∀ i, 0 ≤ S i) (u : ∀ i, S i ≤ 1)
    (ep : ∀ a i b, 0 ≤ e a i b) (et : ∀ a i, ∑ b, e a i b = S i) :
    Nonempty (Lifted h S e) := by
  let D : Option (O × X) → Op ι
    | none => mix p.w S
    | some (a,x) => h.seen S a x
  have d : ∀ t, 0 ≤ D t := by
    rintro (_|⟨a,x⟩)
    · exact mix_nn p.pos _ s
    · exact mix_nn (h.given a x).pos _ s
  obtain ⟨F⟩ := BridgeLift.factor_nonneg D d
  obtain ⟨L⟩ := BridgePVM.dilation A ι (Fin F.n × ι)
  have r (a) (x) := L.refine (F.V (some (a,x)))
    (fun b => mix (h.given a x).w (fun i => e a i b))
    (fun b => mix_nn (h.given a x).pos _ fun i => ep a i b)
    (by rw [mix_sum,F.exact_gram]; simp only [et,D,seen])
  choose P P' using r
  refine ⟨⟨L.n,L.W * F.V none,fun a x => L.W * F.V (some (a,x)),P,?_,P',?_⟩⟩
  · intro a
    simp only [gram_comp L.iso,F.exact_gram,D,h.seen_mean]
  · simp only [← Matrix.mul_sub,gram_comp L.iso]
    have H := F.shift none some (fun t => (UX).w t.2) 1
      (fun t => (UX).pos _) zero_le_one
      (by rw [Fintype.sum_prod_type,one_smul]; exact h.centered S s u)
    rw [Fintype.sum_prod_type,one_smul] at H
    exact H

#print axioms lift
end Letters
end MIPStar.GapFormal.Power
