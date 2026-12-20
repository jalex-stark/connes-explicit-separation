import Connes.GapFormal.FocusLaw

/-! Dinur/paper/costreuse.tex. The exact terminal split equates the
three center marginals with the independent law. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X T I : Type} [Fintype X] [Fintype T] [Fintype I]

namespace Origins

/-- Use the same conditional line and batch mixture for both sides (sec:reuse). -/
def localPair (l : T → LocalTests X) : Origins T X :=
  ⟨fun z => (l z).side,fun z => (l z).side⟩

/-- Fix each full prompt at its sampled value (sec:reuse). -/
def fullPair (b : T → X × X) : Origins T X :=
  ⟨fun z => Draw.point (b z).1,fun z => Draw.point (b z).2⟩

variable (p : Draw T) (m : Menu X) (l r : T → LocalTests X) (b : T → X × X)

/-- A local draw at each address seen by B, and the full pair in physical order. The marginal
constraints are identities of laws (sec:reuse). -/
structure Margins : Prop where
  line : ∀ f, (p.E (fun z => (l z).line.E f)+p.E (fun z => (r z).line.E f))/2 =
    (m.side .line).E f
  batch : ∀ f, (p.E (fun z => (l z).batch.E f)+p.E (fun z => (r z).batch.E f))/2 =
    (m.side .batch).E f
  fullL : ∀ f, p.E (fun z => f (b z).1) = (m.side .full).E f
  fullR : ∀ f, p.E (fun z => f (b z).2) = (m.side .full).E f

/-- Compute the overall line and batch marginal of the mixed test (sec:reuse). -/
lemma mixed_score (h : Margins p m l r b) (f : X → ℝ) :
    (p.E (fun z => (l z).side.E f)+p.E (fun z => (r z).side.E f))/2 =
    W.u*(m.side .line).E f+(1-W.u)*(m.side .batch).E f := by
  simp only [LocalTests.side,blend_E,p.add,p.scale]
  rw [← h.line f,← h.batch f]
  ring

/-- Split the common mixed weight into the exact line and batch shares (sec:reuse). -/
private lemma shares : 2*W.mixedShare*W.u=W.ν .line ∧
    2*W.mixedShare*(1-W.u)=W.ν .batch := by
  norm_num [W.mixedShare,W.ν,W.L,W.R,W.ind,W.both,W.F,W.u]

/-- Balance the two mixed orientations and full comparison against the independent law
(sec:reuse). -/
lemma Margins.balance {p : Draw T} {m : Menu X} {l r : T → LocalTests X}
    {b : T → X × X} (h : Margins p m l r b) (f g : X → ℝ) :
    W.mixedShare*(localPair l).score p f g+W.mixedShare*(localPair r).score p f g+
      W.ν .full*(fullPair b).score p f g = (m.ν.E f+m.ν.E g)/2 := by
  have h₁ := mixed_score p m l r b h f
  have h₂ := mixed_score p m l r b h g
  simp only [score,localPair,fullPair,Draw.point_E,div_eq_mul_inv,p.scale',p.add,
    h.fullL,h.fullR,m.nu_E]
  rw [← shares.1,← shares.2]
  linarith only [congrArg (fun x => W.mixedShare*x) h₁,congrArg (fun x => W.mixedShare*x) h₂]

/-- The signed correction vanishes at the common marginal midpoint (sec:reuse). -/
lemma zero_mean (p : Draw X) (u v : X → I → ℂ) :
    let ξ := p.center p u v
    (p.E (fun i => ip ξ (ξ-u i))+p.E (fun i => ip ξ (ξ-v i)))/2 = 0 := by
  let ξ := p.center p u v
  have h : ip ξ ξ = (1/2:ℝ)*(ip ξ (p.mean u)+ip ξ (p.mean v)) := by
    conv_lhs => rhs; rw [show ξ = (1/2:ℝ) • (p.mean u+p.mean v) from rfl]
    rw [ip_smul_r,ip_add_r]
  simp only [ip_sub_r,p.sub,p.const,← p.mean_ip]
  unfold ξ at h
  linarith only [h]

end Origins
#print axioms Origins.Margins.balance
#print axioms Origins.zero_mean
end MIPStar.GapFormal.ScalePrice
