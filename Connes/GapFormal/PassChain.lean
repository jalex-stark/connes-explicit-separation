import Connes.GapFormal.PassLine

/-! sec:packed. Four steps from one recovered summary to the other. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel

variable {V C ι : Type} [Fintype V] [Fintype C] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Combine two endpoint charges and two copies of the merged comparison (sec:packed). -/
lemma chain {a b c d e : V → C → ι → ℂ} {x y z : ℝ} (ab : length a b ≤ √2*x)
    (bc : length b c ≤ √2*y) (dc : length d c = √2*x) (ed : length e d ≤ √2*z) :
    length a e ≤ √2*(2*x+y+z) := by
  have r := triangle a b e
  have t := triangle b c e
  have s := triangle c d e
  rw [reverse c d,reverse d e] at s
  linarith only [r,t,s,ab,bc,dc,ed]

section
variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)
variable (J : Projectors A ι) (L : Projectors B ι) (X Y : Projectors V ι)

/-- Total disagreement of the two recovered summaries on a common seed branch (sec:packed). -/
def joined (k l : V) := ∑ s, risk (shift T f J X k s) (shift S g L Y l s)
  (dataVector S P v s) mismatch

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- The recovered disagreement is nonnegative (sec:packed). -/
lemma joined_nn (k l : V) : 0 ≤ joined T S f g P v J L X Y k l :=
  sum_nonneg fun _ _ => risk_nn _ _ _ _

variable {P D J L X Y}
    (hd : Apart P D) (hj : Apart J D) (hx : Apart X D)
    (hl : Apart L P) (hy : Apart Y P) (e : Apart J L) (h : Apart J Y)
    (p : Apart X L) (q : Apart X Y)

include hd hj hx hl hy e h p q in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Pass between the recovered endpoints through the two known arrays (sec:packed). -/
theorem junction (k l : V) :
    √(joined T S f g P v J L X Y k l) ≤
      2*√(merged T S f g P D v) + √(charge T D v J X k) + √(charge S P v L Y l) := by
  have a := chain (first T S f g v hd (shift T f J X k)) (endpoint T f v hj hx k)
    (both T S f g v hd) (endpoint S g v hl hy l)
  rw [across _ (shifted_apart T S f g e h p q k l)] at a
  exact le_of_mul_le_mul_left a (by positivity : (0:ℝ) < √2)

end
#print axioms junction
end MIPStar.GapFormal.ScalePrice.Passage
