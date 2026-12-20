import Connes.GapFormal.GeometryInput

/-! Dinur/paper/costdecode.tex, a scalar prediction on labelled
success. Only grouping and postprocessing are used for the endpoint. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Wire
variable {X Y F L ι κ : Type} [Fintype F] [Nonempty F] [DecidableEq F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype L]
open Real

namespace Geometry
variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq D]
  (s : L → Bool) (p : L → F) (g : D → F) (f : C → D)
  (M : POVM L ι) (N : POVM L κ) (A : Lens C ι) (B : Lens C κ)
  (u : ι × κ → ℂ) (t : F → F)

omit [Fintype F] [Nonempty F] in
/-- Applying the same function cannot create a new disagreement (sec:label). -/
lemma post {a b : F} {i j : Bool} :
    i && j && decide (t a ≠ t b) → i && j && decide (a ≠ b) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact fun h => ⟨h.1,fun he => h.2 (congrArg t he)⟩

/-- Distribute a fixed Boolean guard over a sum (sec:label). -/
private lemma ite_sum_zero (b : Bool) (v : C → ℝ) :
    (if b then ∑ a, v a else 0) = ∑ a, if b then v a else 0 := by
  cases b <;> simp

omit [Fintype F] [Nonempty F] in
/-- Group the right answer before bounding successful left prediction error (sec:label). -/
lemma postL :
    Enlarge.wrongL (M:=M) s u B (fun l => t (p l)) (fun z => t (g (f z))) ≤
    ∑ i, ∑ j, if Stack.disagree s (fun _ => true) p g i j then
      pair u (M.E i) ((BridgeHybrid.group B.toProjectors f).E j) else 0 := by
  refine sum_le_sum fun i _ => ?_
  simp only [BridgeHybrid.group,BridgeHybrid.part,pair_sum_r,ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_eq_single (f a)]
  · rw [if_pos rfl]
    split
    · rename_i h
      exact le_of_eq (if_pos (show Stack.disagree s (fun _ => true) p g i (f a) from post t h)).symm
    · split
      · exact pair_nn _ (M.posSemidef i).nonneg (B.pos _)
      · exact le_rfl
  · intro b _ h
    simp [Ne.symm h,pair]
  · simp

omit [Fintype F] [Nonempty F] in
/-- Group the left answer before bounding successful right prediction error (sec:label). -/
lemma postR :
    Enlarge.wrongR (N:=N) s u A (fun l => t (p l)) (fun z => t (g (f z))) ≤
    ∑ i, ∑ j, if Stack.disagree (fun _ => true) s g p i j then
      pair u ((BridgeHybrid.group A.toProjectors f).E i) (N.E j) else 0 := by
  rw [Enlarge.wrongR,sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [BridgeHybrid.group,BridgeHybrid.part,pair_sum_l,ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_eq_single (f a)]
  · rw [if_pos rfl]
    split
    · rename_i h
      exact le_of_eq (if_pos (show Stack.disagree (fun _ => true) s g p (f a) j from post t h)).symm
    · split
      · exact pair_nn _ (A.pos _) (N.posSemidef j).nonneg
      · exact le_rfl
  · intro b _ h
    simp [Ne.symm h,pair]
  · simp

end Geometry
end Wire
#print axioms Wire.Geometry.postL
#print axioms Wire.Geometry.postR
end MIPStar.GapFormal.ScalePrice
