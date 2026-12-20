import Connes.GapFormal.StackDrop

/-! Dinur/paper/costgrove.tex eq:largeractive. The price of
replacing an individual sampled answer by its point mean is C. -/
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

variable [Nonempty F] (S : Scan F ι) (v : ι → ℂ)
local notation "Pts" => (Draw.uniform (Point F))

/-- Squared change from a sampled line effect to its point mean (eq:largeractive). -/
def changeAt (x : Point F) (w : Line F) (i : F) :=
  N₂ ((S.M x).E i *ᵥ v - (S.P x w).E i *ᵥ v)

omit [Nonempty F] in
/-- Compute the contribution to directional variance of a single letter (eq:largeractive). -/
lemma directional (x : Point F) (i : F) :
    (S.lines x).E (fun w => changeAt S v x w i) =
    ip v ((S.M x).E i *ᵥ v) - N₂ ((S.M x).E i *ᵥ v) := by
  have h : (S.lines x).mean (fun w => (S.P x w).E i *ᵥ v) = (S.M x).E i *ᵥ v :=
    (apply_mix (S.lines x) (fun w => (S.P x w).E i) v).symm
  simp only [changeAt,sq_sub,Draw.sub,Draw.add,Draw.const,Draw.scale,
    energy v (HS.orth _ _),← Draw.mean_ip,h,ip_self]
  ring

omit [Nonempty F] in
/-- Sum changes over letters at a fixed point (eq:largeractive). -/
lemma sum_change (x : Point F) :
    (S.lines x).E (fun w => ∑ i, changeAt S v x w i) =
    N₂ v - ip v ((∑ i, ((S.M x).E i)^2) *ᵥ v) := by
  simp only [Draw.sum,directional,sum_sub_distrib,← ip_sum_r,← sum_mulVec,
    (S.M x).sum_eq_one,one_mulVec,ip_self]
  rw [sum_mulVec,ip_sum_r]
  simp only [form_sq (mean_star S x _)]

/-- Averaging all changes yields the primary variance form (eq:largeractive). -/
theorem total_change :
    (Pts).E (fun x => (S.lines x).E (fun w => ∑ i, changeAt S v x w i)) =
      ip v (Channel.variance (primary S) *ᵥ v) := by
  simp only [sum_change,Draw.sub,Draw.const,Channel.variance,primary,sub_mulVec,
    one_mulVec,ip_sub_r,ip_self,m_ip]

/-- Any one predicted letter per point costs at most the full primary variance (eq:largeractive). -/
theorem single_change (f : Point F → F) :
    (Pts).E (fun x => (S.lines x).E (fun w => changeAt S v x w (f x))) ≤
      ip v (Channel.variance (primary S) *ᵥ v) := by
  rw [← total_change]
  exact Draw.mono _ fun x => Draw.mono _ fun w =>
    single_le_sum (f:=changeAt S v x w) (fun _ _ => sq_nonnegative _) (mem_univ _)

#print axioms total_change
#print axioms single_change
end Grove
end MIPStar.GapFormal.ScalePrice
