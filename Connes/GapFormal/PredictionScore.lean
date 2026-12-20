import Connes.GapFormal.CompressedPair

/-! Dinur/paper/costdecode.tex. Interpret the predicted loss on
successful labels as the protocol event on the actual players. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ) (p : Option A → Point F → F)
  (m : Player (scan e M) (fun a => p (some a))) (n : Player (scan e N) (fun a => p (some a)))
local notation "Pts" => (Draw.uniform (Point F))

omit [Nonempty F] [DecidableEq ι] in
/-- Express failure of a scalar comparison as a sum over wrong outcomes (sec:label). -/
lemma wrong_scalar (X : Op ι) (Q : Projectors B κ) (a : F) (g : B → F) :
    pair v X (1 - (HS.coarse Q g).E a) =
    ∑ j, if a ≠ g j then pair v X (Q.E j) else 0 := by
  simp only [pair_sub_r,HS.coarse,BridgeHybrid.group,BridgeHybrid.part]
  rw [← Q.sum,pair_sum_r,pair_sum_r,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases k : a = g j <;> simp [k,eq_comm,pair]

/-- Write one successful prediction test with the line measurement (sec:label). -/
lemma predict_one (z : Point F) (w : Line F) :
    e.predictL N Option.isSome p m.measurement v z w =
    ∑ a, pair v (m.success a) (1-((scan e N).P z w).E (p (some a) z)) := by
  rw [Geometry.predictL,Fintype.sum_option]
  simp only [Stack.disagree,Option.isSome_none,Option.isSome_some,Bool.false_and,
    Bool.true_and,Bool.false_eq_true,if_false,sum_const_zero,zero_add,decide_eq_true_eq]
  exact sum_congr rfl fun a _ => (wrong_scalar v (m.success a) (N.line w)
    (p (some a) z) (e.scalar z)).symm

/-- Exchange the players in a prediction test (sec:label). -/
lemma predict_flip (z : Point F) (w : Line F) :
    e.predictR M Option.isSome p n.measurement v z w =
    e.predictL M Option.isSome p n.measurement (reverse v) z w := by
  rw [Geometry.predictR,Geometry.predictL,sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  simp only [flip_pair,Stack.disagree,Bool.true_and,Bool.and_true,ne_comm]

/-- Average one oriented prediction test to obtain its disagreement cost (sec:label). -/
lemma predict_mean :
    (Pts).E (fun z => (e.lines z).E (fun w =>
      e.predictL N Option.isSome p m.measurement v z w)) = badPred v m (scan e N) := by
  simp only [predict_one,Draw.sum,badPred]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [missLabel,prediction,← m_const (Pts) (1:Op κ),← m_sub,pair_mix_r]
  apply Draw.cong
  intro z
  let x := p (some a) z
  change _ = pair v (m.success a) (1 - mix (e.lines z).w (fun w =>
      ((scan e N).P z w).E x))
  conv_rhs => rw [← m_const (e.lines z) (1:Op κ),← m_sub,pair_mix_r]
  rfl

/-- The prediction loss of the protocol equals the mean prediction error (sec:label). -/
theorem actual_loss :
    e.rawL M N Option.isSome p m.measurement n.measurement v = err₂ v m n := by
  simp only [Geometry.rawL,predict_flip,div_eq_mul_inv,Draw.scale',Draw.add,
    predict_mean,err₂,add_comm]

#print axioms predict_mean
#print axioms actual_loss
end Grove
end MIPStar.GapFormal.ScalePrice
