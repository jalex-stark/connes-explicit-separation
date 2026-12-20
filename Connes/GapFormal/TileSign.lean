import Connes.GapFormal.TileMask

/-! costpacked.tex. Hidden scalar cost at fixed incident index and label. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable (D : Design F V) (P : Pairing F V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

/-- Reject unequal vector summaries (sec:packed). -/
def disagree (f : A → V) (g : B → V) (a : A) (b : B) := decide (f a ≠ g b)

/-- Joint law of the hidden nonzero multiplier and private complement (sec:packed). -/
def blind := (U Fˣ).product (U V)

/-- Sample the hidden plane argument conditional on index and position (sec:packed). -/
def zed (j : Index) (i : Diag) (y : Fˣ × V) := D.point j i y.1.val y.2

omit [Fintype A] [Fintype B] in
/-- Bound the conditional sign error by the vector disagreement price (sec:packed). -/
lemma cap (j : Index) (i : Diag) (T : V →ₗ[F] V) (f : A → V) (g : B → V) :
    SignBound blind.w
      (fun y a => P.twist.bit (f a) (T (zed D j i y)))
      (fun y b => P.twist.bit (g b) (T (zed D j i y))) (disagree f g) price := by
  intro a b
  by_cases k : f a = g b
  · simp [k,disagree]
  have u := D.dispute P j i _
    (((P.twist.right (f a)).comp T.toAddMonoidHom).xor
      ((P.twist.right (g b)).comp T.toAddMonoidHom))
  rw [if_pos (show disagree f g a b = true by simp [disagree,k])]
  let m (y : Fˣ × V) := P.twist.bit (f a) (T (zed D j i y)) ^^
    P.twist.bit (g b) (T (zed D j i y))
  refine le_trans (b:=blind.E fun y => flag (m y)) ?_ ?_
  · refine le_of_eq (sum_congr rfl fun y _ => ?_)
    change (if m y then blind.w y else 0) = blind.w y * flag (m y)
    cases m y <;> simp [flag]
  · rw [blind,Draw.product_E]
    exact u

/-- Apply the sign estimate to the physical answer measurements (sec:packed). -/
lemma fixed (j : Index) (i : Diag) (T : V →ₗ[F] V) (f : A → V) (g : B → V)
    (M : Projectors A ι) (N : Projectors B κ) :
    blind.E (fun y => (Board.term v (BridgePath.joint M N
      (fun a => P.twist.bit (f a) (T (zed D j i y)))
      (fun b => P.twist.bit (g b) (T (zed D j i y)))))^2)
      ≤ 4*price*event v M N (disagree f g) := by
  simp only [Board.term,BridgePath.joint,sign_cost,Draw.scale]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (average_sign v M N (cap D P j i T f g)) (by norm_num)

#print axioms cap
#print axioms fixed
end MIPStar.GapFormal.ScalePrice.Tile
