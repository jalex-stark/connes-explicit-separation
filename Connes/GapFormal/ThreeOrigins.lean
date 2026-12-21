import Connes.GapFormal.AddressDrift
import Connes.GapFormal.AddressGap

/-! Dinur/paper/costreuse.tex, the exact signed correction and the
variance in the law of three events (sec:reuse). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X T I : Type} [Fintype X] [Fintype T] [Fintype I]

section

/-- Conditional law of the two vectors used to compute a midpoint. At the full comparison the two
laws will be point masses. -/
structure Origins (T X : Type) [Fintype X] where
  left : T → Draw X
  right : T → Draw X

namespace Origins
variable (a : Origins T X) (p : Draw T) (u v : X → I → ℂ)

/-- Midpoint of the two conditional vector means. -/
def center (i : T) := (a.left i).center (a.right i) u v
/-- Spread about the conditional midpoint. -/
def variance (i : T) := (a.left i).variation (a.right i) u v (a.center u v i)
/-- Average of two marginal scores over the common origin. -/
def score (f g : X → ℝ) :=
  p.E fun z => ((a.left z).E f+(a.right z).E g)/2

variable {c : ℝ} (E : T → Op I) (C : T → I → ℂ)
  (hc : ∀ z, Orth (E z)) (hm : ∀ z, N₂ (a.center u v z-C z) ≤ c*a.variance u v z)

/-- Assemble a local event with its center and displacement guarantee. -/
def focus (hc : ∀ z, Orth (E z))
    (hm : ∀ z, N₂ (a.center u v z-C z) ≤ c*a.variance u v z) : Focus T I c where
  E := E
  m := a.center u v
  C := C
  w := a.variance u v
  proj := hc
  pos _ := Draw.variation_nn ..
  move := hm

/-- Recover the displacement allowance from the conditional squared distances. -/
theorem deviation (ξ : I → ℂ) :
    (a.focus u v E C hc hm).variation p ξ =
    a.score p (fun x => N₂ (u x-ξ)) (fun y => N₂ (v y-ξ)) := by
  refine p.cong fun z => ?_
  change N₂ (ξ-a.center u v z)+a.variance u v z =
    (a.left z).variation (a.right z) u v ξ
  rw [change_center u v (a.left z) (a.right z) ξ,Stack.flip_sub,add_comm]
  rfl

/-- Express the signed correction as an average of linear displacement terms. -/
theorem offset (ξ : I → ℂ) :
    (a.focus u v E C hc hm).correction p ξ =
    a.score p (fun x => ip ξ (ξ-u x)) (fun y => ip ξ (ξ-v y)) := by
  refine p.cong fun z => ?_
  change ip ξ (ξ-a.center u v z) = _
  simp only [center,Draw.center,ip_sub_r,ip_smul_r,ip_add_r,Draw.mean_ip,
    Draw.sub,Draw.const]
  ring

end Origins

end

/-! Dinur/paper/costreuse.tex. The exact terminal split equates the
three center marginals with the independent law (sec:reuse). -/
namespace Origins

/-- Use the same conditional line and batch mixture for both sides. -/
def localPair (l : T → LocalTests X) : Origins T X :=
  ⟨fun z => (l z).side,fun z => (l z).side⟩

/-- Fix each full prompt at its sampled value. -/
def fullPair (b : T → X × X) : Origins T X :=
  ⟨fun z => Draw.point (b z).1,fun z => Draw.point (b z).2⟩

variable (p : Draw T) (m : Menu X) (l r : T → LocalTests X) (b : T → X × X)

/-- A local draw at each address seen by B, and the full pair in physical order. The marginal
constraints are identities of laws. -/
structure Margins : Prop where
  line : ∀ f, (p.E (fun z => (l z).line.E f)+p.E (fun z => (r z).line.E f))/2 =
    (m.side .line).E f
  batch : ∀ f, (p.E (fun z => (l z).batch.E f)+p.E (fun z => (r z).batch.E f))/2 =
    (m.side .batch).E f
  fullL : ∀ f, p.E (fun z => f (b z).1) = (m.side .full).E f
  fullR : ∀ f, p.E (fun z => f (b z).2) = (m.side .full).E f

/-- Compute the overall line and batch marginal of the mixed test. -/
lemma mixed_score (h : Margins p m l r b) (f : X → ℝ) :
    (p.E (fun z => (l z).side.E f)+p.E (fun z => (r z).side.E f))/2 =
    W.u*(m.side .line).E f+(1-W.u)*(m.side .batch).E f := by
  simp only [LocalTests.side,blend_E,p.add,p.scale]
  rw [← h.line f,← h.batch f]
  ring

/-- Split the common mixed weight into the exact line and batch shares. -/
private lemma shares : 2*W.mixedShare*W.u=W.ν .line ∧
    2*W.mixedShare*(1-W.u)=W.ν .batch := by
  norm_num [W.mixedShare,W.ν,W.L,W.R,W.ind,W.both,W.F,W.u]

/-- Balance the two mixed orientations and full comparison against the independent law. -/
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

/-- The signed correction vanishes at the common marginal midpoint. -/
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

/-! Dinur/paper/costreuse.tex, exact centering in the game-level
detection structure, allowing one common local dilation on each side (sec:reuse). -/
open Real

namespace Origins

omit [Fintype I] in
/-- A point draw has its observed vector as its mean. -/
lemma point_mean (x : X) (u : X → I → ℂ) : (Draw.point x).mean u = u x := by
  classical
  simp [Draw.mean,Draw.point,ite_smul]

omit [Fintype I] [Fintype T] in
/-- The full-prompt center is the arithmetic midpoint of the observed vectors. -/
lemma full_mid (b : T → X × X) (u v : X → I → ℂ) (z : T) :
    (fullPair b).center u v z = (1/2:ℝ) • (u (b z).1+v (b z).2) := by
  rw [center,Draw.center,fullPair,point_mean,point_mean]

omit [Fintype T] in
/-- Choosing the midpoint incurs zero displacement. -/
lemma fixed_move (a : Origins T X) (u v : X → I → ℂ) (z : T) :
    N₂ (a.center u v z-a.center u v z) ≤ 0*a.variance u v z := by
  simp [BridgeJoin.sq]

variable {p : Draw T} {m : Menu X} {l r : T → LocalTests X} {b : T → X × X}
  {t : Tariff} (e : Ledger) (u v : X → I → ℂ)
  (E D H : T → Op I) (C K : T → I → ℂ)
  (he : ∀ z, Orth (E z)) (hd : ∀ z, Orth (D z)) (hh : ∀ z, Orth (H z))
  (hc : ∀ z, N₂ ((localPair l).center u v z-C z) ≤ t.c*(localPair l).variance u v z)
  (hk : ∀ z, N₂ ((localPair r).center u v z-K z) ≤ t.c*(localPair r).variance u v z)

include he hd hh hc hk in
/-- Deducing Detection from three concrete event estimates. The variance and centering equalities
are derived from marginal identities. -/
theorem Margins.detection (h : Margins p m l r b) {R Y : ℝ}
    (ht : e.Transcript t R Y)
    (h₀ : let ξ := m.ν.center m.ν u v
          W.γ*N₂ ξ ≤ p.E (fun z => N₂ (E z *ᵥ ξ))+p.E (fun z => N₂ (D z *ᵥ ξ))+
            p.E (fun z => N₂ (H z *ᵥ ξ)))
    (h₁ : p.E (fun z => N₂ (E z *ᵥ C z))+p.E (fun z => N₂ (D z *ᵥ K z)) ≤
      2*t.T*e.mixed)
    (h₂ : p.E (fun z => N₂ (H z *ᵥ ((1/2:ℝ) • (u (b z).1+v (b z).2)))) ≤
      (2*R+√(t.TB*e.B))^2) :
    Nonempty (Detection t e (N₂ (m.ν.center m.ν u v))
      (m.ν.variation m.ν u v (m.ν.center m.ν u v))) := by
  have hf := fixed_move (fullPair b) u v
  refine ⟨⟨T,I,p,m.ν.center m.ν u v,(localPair l).focus u v E C he hc,
    (localPair r).focus u v D K hd hk,
    (fullPair b).focus u v H ((fullPair b).center u v) hh hf,R,Y,
    rfl,?_,?_,h₀,h₁,ht,?_⟩⟩
  · rw [offset,offset,offset,h.balance]
    exact zero_mean _ _ _
  · rw [deviation,deviation,deviation,h.balance]
    rfl
  · simpa only [Focus.localMass,focus,full_mid] using h₂

end Origins

end MIPStar.GapFormal.ScalePrice
