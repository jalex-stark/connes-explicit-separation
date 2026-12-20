import Connes.GapFormal.RawOrdinary

/-! costfirst.tex. All q parameters, counting only the distinct pairs for the lower bound. -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Fault
variable [DecidableEq F] (S H : Scan F ι) (s : Slots e L T)
  (Q : L → Projectors B ι) (f : L → T → B → F)

variable (u : ι → ℂ)

omit [DecidableEq F] in
/-- Retain only distinct slot pairs to lower bound the mean line leakage (sec:intermediate). -/
lemma floor :
    (1-1/262144)*S.amount u ≤ (Lns).E (fun w => debt S u (s.atPt w)) := by
  simp only [expand]
  rw [Draw.flip]
  refine le_trans (le_of_eq (Draw.const (Par) _).symm) ((Par).mono fun i => ?_)
  rw [Draw.flip]
  have g : (Par).E (fun j => S.amount u -
      if i = j then S.amount u else 0) = (1-1/262144)*S.amount u := by
    rw [Draw.sub,Draw.const,s.diagonal]
    ring
  rw [← g]
  apply (Par).mono
  intro j
  by_cases a : i = j
  · rw [if_pos a,sub_self]
    exact (Lns).nn fun _ => Draw.nn _ fun _ => leak_nn _ _ _
  rw [if_neg a,sub_zero,s.pair i j a (S.original u)]
  exact le_rfl

/-- Control discounted leakage by ordinary loss and its negative square (sec:intermediate). -/
theorem ceiling (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i))
    (h : ∀ w, free S (Q w)) :
    (1-1/262144)*S.amount u ≤
    5*ip u (ordinary S H *ᵥ u) - 4*N₂ (ordinary S H *ᵥ u) := by
  have c := (Lns).mono fun w => debt_bound S u (s.atPt w) (Q w) (f w) (h w)
  rw [Draw.sub,Draw.scale,Draw.scale] at c
  refine (floor S s u).trans (c.trans ?_)
  rw [← ordinary_eq S H s Q f g k,apply_mix,Draw.mean_ip]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ((Lns).jensen _) (by norm_num))

#print axioms floor
#print axioms ceiling
end Fault
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
