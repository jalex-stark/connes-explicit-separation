import Connes.GapFormal.AlignCut
import Connes.GapFormal.StageTransfer

/-! Dinur/paper/costdirect.tex eq:Efull. The three changes required
by the packed prefix estimate, for either placement of the full prompt. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real ScalePrice ScalePrice.Stack
local notation "N₂" => BridgeJoin.sq
variable {X Y A B L : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype L] [DecidableEq L] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} {t : ScalePrice.Tariff} (b : Fees t)
  (S : Exposure G b.price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)
  (sep : Signal.Separate S) (h : ∀ u v, G.V x y u v = true → f u = g v)

/-- Weighted local loss plus the entropy charge for one pair (eq:Efull). -/
def stageBill := t.k*Signal.loss S x y+S.D x y

/-- The stage charge is nonnegative (eq:Efull). -/
lemma bill_nn : 0 ≤ stageBill b S x y :=
  add_nonneg (mul_nonneg t.pos.1.le (event_nn _ _ _ _)) (S.nonneg x y)

include sep h

/-- Derive all three transfer estimates with the full prompt on the left (eq:Efull). -/
theorem full_left :
    HandOff (coarse (S.P x).toProjectors f) (flipped (coarse (S.Q y).toProjectors g))
      (rect (S.v y)) (rect (S.u x)) b.TK (stageBill b S x y) := by
  obtain ⟨_,hf,_,he⟩ := prefix_change b S x y f g sep h
  refine ⟨⟨(S.P x).cut,⟨(S.P x).hermitian,(S.P x).twice⟩,commute_cut _ _,?_⟩,?_,?_⟩
  · rw [← left_only (S.P x) (S.Q y) (S.fix_v y),← apply_left,← matched,
      ← rect_sub,rect_sq]
    exact hf
  · rw [matched_wrong]
    exact he
  · rw [← rect_sub,rect_sq]
    exact (S.separation b.sep x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg t.pos.1.le (event_nn _ _ _ _))) (by norm_num))

/-- Derive the same estimates with the full prompt on the right (eq:Efull). -/
theorem full_right :
    HandOff (coarse (S.Q y).toProjectors g) (flipped (coarse (S.P x).toProjectors f))
      (rect (S.u x))ᵀ (rect (S.v y))ᵀ b.TK (stageBill b S x y) := by
  obtain ⟨hf,_,he,_⟩ := prefix_change b S x y f g sep h
  refine ⟨⟨(S.Q y).cut,⟨(S.Q y).hermitian,(S.Q y).twice⟩,commute_cut _ _,?_⟩,?_,?_⟩
  · rw [← right_only (S.P x) (S.Q y) (S.fix_u x),← apply_right,← matched,
      ← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq]
    exact hf
  · rw [matched_wrong']
    exact he
  · rw [← Matrix.transpose_sub,transpose_sq,diff,dot_sym,add_comm (sqF (rect (S.v y))),
      ← diff,← rect_sub,rect_sq]
    exact (S.separation b.sep x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg t.pos.1.le (event_nn _ _ _ _))) (by norm_num))

#print axioms full_left
#print axioms full_right
end MIPStar.GapFormal.HS
