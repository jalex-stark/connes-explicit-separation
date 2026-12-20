import Connes.GapFormal.Exclusive

/-! Dinur/paper/costdecode.tex eq:cutoff. Both exclusive outcomes
cost at most the actual disagreement, while the difference costs twice. -/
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


open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))

variable (e)

/-- Mismatch with the first measurement averaged over private lines (eq:cutoff). -/
def half (x : Point F) (w : Line F) :=
  N₂ v - ∑ i, pair v (((S₁).M x).E i) (((S₂).P x w).E i)

/-- Averaging the one-sided comparison recovers ordinary disagreement (eq:cutoff). -/
theorem half_total :
    (Pts).E (fun z => (e.lines z).E (half v e M N z)) = e.rawP M N v := by
  rw [← primary_score,mainLoss,ordinary,sub_mulVec,one_mulVec,ip_sub_r,ip_self,valueOp,m_ip]
  have p (x : Point F) (i : F) :
      pair v (((S₁).M x).E i) (((S₂).M x).E i) =
      (e.lines x).E (fun w => pair v (((S₁).M x).E i) (((S₂).P x w).E i)) := by
    rw [Scan.M,Scan.M,Leakage.avg,Leakage.avg,pair_mix_r]; rfl
  unfold half
  simp only [Draw.sub,Draw.const,sum_mulVec,ip_sum_r,primary,Actor.mean_op,
    apart_pair,p,Draw.sum]

variable (D : POVM F ι) (Q : Projectors F κ)
/-- Total unmatched mass of a POVM and a projective measurement (eq:cutoff). -/
def total := N₂ v - ∑ i, pair v (D.E i) (Q.E i)
/-- Sum of squared component norms over the shared outcome alphabet (eq:cutoff). -/
def weightAll (Z : Op ι → Op κ → ι × κ → ℂ) := ∑ i, N₂ (Z (D.E i) (Q.E i))

omit [Field F] [DecidableEq F] in
/-- Left exclusive cost is bounded by the mismatch (eq:cutoff). -/
lemma first : weightAll D Q (onlyL v) ≤ total v D Q := by
  have a (i : F) : D.E i ≤ 1 :=
    (single_le_sum (f:=D.E) (fun j _ => (D.posSemidef j).nonneg)
      (mem_univ i)).trans_eq D.sum_eq_one
  refine (sum_le_sum fun i _ => bound_L v _ _ (D.posSemidef i).nonneg (a i)
    (HS.orth Q i)).trans_eq ?_
  simp only [pair_sub_r,sum_sub_distrib,← pair_sum_l,D.sum_eq_one,pair_one,total]

omit [Field F] [DecidableEq F] in
/-- Right exclusive cost is bounded by the mismatch (eq:cutoff). -/
lemma second : weightAll D Q (onlyR v) ≤ total v D Q := by
  have a (i : F) : D.E i ≤ 1 :=
    (single_le_sum (f:=D.E) (fun j _ => (D.posSemidef j).nonneg)
      (mem_univ i)).trans_eq D.sum_eq_one
  refine (sum_le_sum fun i _ => bound_R v _ _ (D.posSemidef i).nonneg (a i)
    (HS.orth Q i)).trans_eq ?_
  simp only [pair_sub_l,sum_sub_distrib,← pair_sum_r,Q.sum,pair_one,total]

/-- Difference of the two lifted actions on the vector (eq:cutoff). -/
def difference (X : Op ι) (Y : Op κ) := (AL).op X *ᵥ v - (BR).op Y *ᵥ v

omit [Field F] [DecidableEq F] in
/-- Total squared difference costs at most twice the mismatch (eq:cutoff). -/
lemma joint : weightAll D Q (difference v) ≤ 2*total v D Q := by
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (first v D Q) (second v D Q))
  rw [weightAll,weightAll,weightAll,← sum_add_distrib]
  exact sum_congr rfl fun i _ => separated v _ _ (HS.orth Q i)

#print axioms half_total
#print axioms first
#print axioms second
#print axioms joint
end Grove
end MIPStar.GapFormal.ScalePrice
