import Connes.GapFormal.ArcBudget

/-! costfirst.tex. Spend both orientations before the final average. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Data" => (Draw.product (Pairs) (Wts))

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- The full transcript comparison weight covers its coefficient (sec:intermediate). -/
lemma charge_b :
    100*startCost u M N p w ≤ 14400*(wB*startCost u M N p w) := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [wB,fullRate]) (cross_nn ..)

/-- Balance the two one-sided charges across physical orientations (sec:intermediate). -/
lemma balanced (h : Covers u M N P Q) :
    firstCharge u M N P Q r e c p w+firstCharge (reverse u) N M Q P r e c p w ≤
      14400*(ordered u M N r e c p w+ordered (reverse u) N M r e c p w) := by
  have l : reverse (reverse u) = u := rfl
  rw [firstCharge,firstCharge,l,ordered,ordered]
  linarith only [account u M N P Q r e c p w h false,account u M N P Q r e c p w h true,
    charge_b u M N p w,charge_b (reverse u) N M p w]

/-- Lower bound the ideal average comparison cost using the old game gap (sec:intermediate). -/
theorem covered (h : Covers u M N P Q) (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤ 14400*ideal u M N r e c := by
  have a := orientation u M N P Q r e c q
  have b := orientation (reverse u) N M Q P r e c q
  rw [reversed] at b
  have k := (Data).mono fun z => balanced u M N P Q r e c z.1 z.2 h
  rw [Draw.add,Draw.scale] at k
  unfold ideal
  conv_rhs => rhs; simp only [div_eq_mul_inv,Draw.scale']
  linarith only [a,b,k]

#print axioms balanced
#print axioms covered
end MIPStar.GapFormal.ScalePrice.First.Arc
