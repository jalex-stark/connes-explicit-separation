import Connes.GapFormal.SlotLower

/-! costfirst.tex and costpacked.tex. A projective loss bound covers every finite POVM. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform


open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix
open scoped Kronecker
variable {X Y : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

/-- Extend a uniform projective loss bound to finite-dimensional value by dilation
(sec:intermediate). -/
theorem pvm_bound (G : Game X Y A B) (ht : G.total ≠ 0) {δ : ℝ} (hv : 0 ≤ 1-δ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (u : ι × κ → ℂ) (M : X → Projectors A ι) (N : Y → Projectors B κ),
      δ*BridgeJoin.sq u ≤ GapFormal.loss G M N u) :
    G.qValue ≤ 1-δ := by
  apply Game.qValue_le _ hv
  intro ι κ _ _ _ _ S
  obtain ⟨l⟩ := BridgePVM.dilation A ι ι
  obtain ⟨r⟩ := BridgePVM.dilation B κ κ
  choose M hm using fun x => Enlarge.realize l (S.alice x)
  choose N hn using fun y => Enlarge.realize r (S.bob y)
  let u := (l.W ⊗ₖ r.W) *ᵥ S.ψ
  have v : BridgeJoin.sq u = 1 := by
    have a := congrArg Complex.re S.norm_ψ
    rw [dot_sq,Complex.ofReal_re,Complex.one_re] at a
    rw [← pair_one,pair_factor,Matrix.mul_one,Matrix.mul_one,l.iso,r.iso,pair_one]
    exact a
  have c (x y i j) : BridgeJoin.pair u ((M x).E i) ((N y).E j) = S.corr x y i j := by
    rw [pair_factor,hm x i,hn y j]
    rfl
  have k : GapFormal.loss G M N u = 1-G.winProb S.corr := by
    unfold GapFormal.loss avg reject
    simp only [complement,v,mul_sub,mul_one,sum_sub_distrib,
      G.sum_μ ht,Game.winProb]
    simp only [event,c]
  have a := h u M N
  rw [v,k] at a
  linarith only [a]

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- The first comparison before repetition, with its full unnormalised question weights
(sec:intermediate). -/
theorem finite (q : Fintype.card F = 2^18) : (game r e c d).qValue ≤ 1-1/14500 :=
  pvm_bound _ (by rw [total]; norm_num) (by norm_num)
    (fun u M N => lower r e c d u M N q)

#print axioms pvm_bound
#print axioms finite
end MIPStar.GapFormal.ScalePrice.First.Slot
