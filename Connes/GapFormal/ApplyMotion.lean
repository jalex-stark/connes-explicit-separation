import Connes.GapFormal.Aggregate
import Connes.GapFormal.VectorCost

/-! Dinur/paper/costmoving.tex, sec:moving. Specialize to measurements from costexpose.tex,
lem:exposed, for either the P law alone or the three-test mixture. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y A B ι κ J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A probability average of the cut projections is an effect (sec:moving). -/
private lemma average_effect (p : Draw X) (P : X → Lens A ι) :
    0 ≤ mix p.w (fun x => (P x).cut) ∧ mix p.w (fun x => (P x).cut) ≤ 1 := by
  let L : Family p ι :=
    ⟨fun x => (P x).cut,fun _ => 0,fun x => ⟨(P x).hermitian,(P x).twice⟩,
      fun _ => Matrix.mulVec_zero _⟩
  exact L.contraction

variable [Nonempty X] [Nonempty Y] {G : Game X Y A B} {price : J → Penalty}
  (S : Exposure G price ι κ) (p : Draw X) (q : Draw Y)

/-- Lift Alice's cuts and one-question vectors to the shared space (sec:moving). -/
def left : Family p (ι × κ) where
  P x := (S.P x).cut ⊗ₖ (1 : Op κ)
  U := S.u
  orth x := Orth.tensor ⟨(S.P x).hermitian,(S.P x).twice⟩ Orth.identity
  fixed := S.fix_u

/-- Lift Bob's cuts and one-question vectors to the shared space (sec:moving). -/
def right : Family q (ι × κ) where
  P y := (1 : Op ι) ⊗ₖ (S.Q y).cut
  U := S.v
  orth y := Orth.tensor Orth.identity ⟨(S.Q y).hermitian,(S.Q y).twice⟩
  fixed := S.fix_v

/-- The two lifted families commute across players (sec:moving). -/
lemma opposite : Opposite (left S p) (right S q) := by
  intro x y
  simp only [left,right,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- The joint cut is the same tensor product as in the exposure (sec:moving). -/
lemma product_eq (x : X) (y : Y) : joint (left S p) (right S q) x y = S.both x y := by
  simp only [joint,left,right,Exposure.both,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Average Alice's cut before tensoring with the right identity (sec:moving). -/
lemma mean_left :
    (left S p).M = mix p.w (fun x => (S.P x).cut) ⊗ₖ (1 : Op κ) := by
  ext i j
  simp only [Family.M,mix,left,Matrix.sum_apply,Matrix.smul_apply,kroneckerMap_apply,
    Finset.sum_mul,smul_mul_assoc]

/-- Average Bob's cut before tensoring with the left identity (sec:moving). -/
lemma mean_right :
    (right S q).M = (1 : Op ι) ⊗ₖ mix q.w (fun y => (S.Q y).cut) := by
  ext i j
  simp only [Family.M,mix,right,Matrix.sum_apply,Matrix.smul_apply,kroneckerMap_apply,
    Finset.mul_sum,mul_smul_comm]

variable {p q} {μ : Draw (X × Y)} {s t k c : ℝ}

/-- Use the two marginal spectral frames to construct one feasible center (sec:moving). -/
lemma local_feasible (hs : 0 < s) (sc : Scalar t k c) :
    let L := left S p
    let R := right S q
    ∃ a b C, smooth s L.M *ᵥ a = p.mean L.U ∧ smooth s R.M *ᵥ b = q.mean R.U ∧
      Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C := by
  obtain ⟨h₁,h₂⟩ := average_effect p S.P
  obtain ⟨h₃,h₄⟩ := average_effect q S.Q
  dsimp only
  rw [mean_left,mean_right]
  exact sc.product h₁ h₂ h₃ h₄ hs _ _

/-- Local measurements remain fixed while choosing the center C (sec:moving). -/
theorem motion (w : Coupled p q μ s)
    (hs : 0 < s) (hu : s ≤ 1/32) (ht : 1 ≤ t) (hk : 0 ≤ k) (hkt : k ≤ t)
    (hc : 0 ≤ c) (sc : Scalar t k c) :
    let L := left S p
    let R := right S q
    ∃ C, bill L R μ S.z t C ≤ H t k c s*d L R μ S.z+(t-k)*dIn L R μ S.z ∧
      ∀ ξ, N₂ (C-ξ) ≤ (1+c)*p.variation q S.u S.v ξ := by
  obtain ⟨a,b,C,h₁,h₂,h₃⟩ := local_feasible (p := p) (q := q) S hs sc
  have f (x y) : joint (left S p) (right S q) x y *ᵥ S.z x y = S.z x y := by
    rw [product_eq]
    exact S.fix_z ..
  exact ⟨C,(opposite S p q).motion w f hs hu ht hk hkt hc h₁ h₂ h₃⟩

#print axioms product_eq
#print axioms motion
end MIPStar.GapFormal.Moving
