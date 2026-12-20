import Connes.GapFormal.RawFull
import Connes.GapFormal.RawActive

/-! costfirst.tex. Average the repeated ordinary view over the two orientations. -/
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

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Equal outcome operators identify projective measurements (sec:intermediate). -/
lemma same_projectors (P R : Projectors B ι) (h : ∀ i, P.E i = R.E i) : P = R := by
  cases P
  cases R
  simp only at h
  congr
  exact funext h

variable (a : Probe s M B) (b : Probe s N B)
include b in
/-- Compute the one-sided price for the actual raw comparison (sec:intermediate). -/
lemma oriented :
    midM v (scan e M) + Fee.d*midV v (scan e M) +
      credit*inputV (reverse v) (scan e N) ≤
    (2*qP+qJ)*e.rawP M N v := by
  have h (w : L) (i : T) :
      ((BR).reader (scan e N)).P (s.atPt w i) (s.prompt w i) =
        HS.coarse ((BR).pvm (b.Q w)) (b.read w i) := by
    change (BR).pvm ((scan e N).P (s.atPt w i) (s.prompt w i)) = _
    rw [b.observed]
    apply same_projectors
    intro c
    simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Actor.pvm,map_sum]
    exact sum_congr rfl fun j _ => by split <;> simp
  have g := to_forms (Fault.full ((AL).reader (scan e M)) ((BR).reader (scan e N)) s
    (fun w => (BR).pvm (b.Q w)) b.read (Actor.opposed _ _ _ _ Actor.apart) rfl h
    (fun _ _ _ _ _ => (Actor.apart _ _).symm)) v
  rw [Actor.spent_op,Actor.D_op,left_form,spent_trace,sub_mulVec,
    smul_mulVec,smul_mulVec,ip_sub_r,ip_smul_r,ip_smul_r,Actor.var_op,right_form] at g
  unfold midM midV inputV
  apply le_sub_iff_add_le.mp
  rw [← primary_score]
  exact g

include a b in
/-- Average the raw price with the two roles exchanged (sec:intermediate). -/
theorem average :
    mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
      qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawP M N v) := by
  have u := oriented v M N b
  have c := oriented (reverse v) N M a
  rw [turnP,show reverse (reverse v) = v from rfl] at c
  unfold mBar cBar vBar
  linarith only [u,c]

/-- Obtain both raw physical failure and successful prediction bounds (sec:intermediate). -/
theorem estimates (a : Review s M f B) (b : Review s N f B)
    (g : ScoreBound m) (h : ScoreBound n) :
    fail₂ v m n ≤ 2*21^2*e.rawP M N v ∧
    (1-slope)*√(err₂ v m n) ≤ √(2*e.rawP M N v) + slope*√(fail₂ v m n) := by
  have z := active_both v M N b m n a
  exact ⟨failure v M N m n (receipt m g a.travel a.moves)
    (receipt n h b.travel b.moves) (average v M N a.toProbe b.toProbe) z,z⟩

#print axioms average
#print axioms estimates
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
