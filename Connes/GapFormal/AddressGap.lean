import Connes.GapFormal.LabelDetection

/-! Dinur/paper/costpacked.tex, the address gap and the discrepancy
test at the common vector. An address can have zero probability. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Decoder
variable {F A B X Y I J Z ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype I] [Fintype J] [Fintype Z] [Fintype F] [DecidableEq F]

/-- Only the independent old question law, recovery and discrepancy test are used in this part of
the argument (sec:packed). -/
structure Addresses (X Y A B I J Z F : Type) [Fintype X] [Fintype Y]
    [Fintype I] [Fintype J] [Fintype Z] [DecidableEq F] where
  G : Game X Y I J
  α : Draw X
  β : Draw Y
  p : Draw Z
  nonzero : G.total ≠ 0
  gap : G.qValue ≤ 1-975/1000
  free : ∀ x y, G.μ x y = α.w x*β.w y
  readX : X → A → I
  readY : Y → B → J
  f : X → Y → Z → A → F
  g : X → Y → Z → B → F
  s : A → Bool
  t : B → Bool
  detect : ∀ x y a b, reject G x y (readX x a) (readY y b) → s a → t b →
    p.E (fun z => if f x y z a = g x y z b then 1 else 0) ≤ 2/262144

namespace Addresses
variable (d : Addresses X Y A B I J Z F)
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : X → Projectors A ι) (Q : Y → Projectors B κ) (u : ι × κ → ℂ)

omit [Fintype A] [Fintype B] [Fintype F] in
/-- The address game average factors into its two independent laws (sec:packed). -/
lemma independent (v : X → Y → ℝ) : avg d.G v = d.α.E (fun x => d.β.E (v x)) := by
  simp only [avg,Draw.E,d.free,Finset.mul_sum,mul_assoc]

omit [Fintype F] in
/-- At any vector the address test rejects at least 0.975 times the vector mass (sec:packed). -/
theorem loss_bound :
    975/1000*N₂ u ≤ d.α.E fun x => d.β.E fun y =>
      event u (P x) (Q y) fun a b => reject d.G x y (d.readX x a) (d.readY y b) := by
  classical
  have h := common_loss d.G d.nonzero d.gap (fun x => BridgeHybrid.group (P x) (d.readX x))
    (fun y => BridgeHybrid.group (Q y) (d.readY y)) u
  simpa only [GapFormal.loss,d.independent,event_group] using h

/-- Count both failures. Each label is measured independently of the hash index at the common
vector, with arbitrary entanglement between sides (sec:packed). -/
theorem common :
    W.γ*N₂ u ≤ d.α.E (fun x => N₂ (failL (P x) d.s *ᵥ u))+
      d.β.E (fun y => N₂ (failR (Q y) d.t *ᵥ u))+
      d.α.E (fun x => d.β.E (fun y => d.p.E (fun z =>
        N₂ (Stack.mismatch (P x) (Q y) d.s d.t (d.f x y z) (d.g x y z) *ᵥ u)))) := by
  rw [coefficient,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (d.loss_bound P Q u)
    (by norm_num [separation] : 0 ≤ separation)).trans ?_
  have he := d.α.mono fun x => d.β.mono fun y =>
    at_pair (P x) (Q y) d.s d.t u d.p (d.f x y) (d.g x y)
      (fun a b => reject d.G x y (d.readX x a) (d.readY y b)) (d.detect x y)
  simpa only [d.β.scale,d.α.scale,d.β.add,d.α.add,d.β.const,d.α.const] using he

end Addresses
end Decoder
#print axioms Decoder.Addresses.loss_bound
#print axioms Decoder.Addresses.common
end MIPStar.GapFormal.ScalePrice
