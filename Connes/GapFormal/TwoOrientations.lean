import Connes.GapFormal.BatchEvent
import Connes.GapFormal.LocalDensity

/-! Dinur/paper/costbatch.tex and costweighted.tex, eq:finalbatch. Average over the two possible
choices of player receiving the line question. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
local notation "Pts" => (Draw.uniform (Point F))
local notation "U₁₂" => (Draw.uniform (Fin 12))

open Decoder Fee

/-- Ordinary disagreement is invariant under exchanging the players (eq:finalbatch). -/
theorem turnP :
    e.rawP N M (reverse v) = e.rawP M N v := by
  refine Draw.cong _ fun x => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  rw [← reversed_event (M.line w) (N.line t) v]
  simp only [ne_comm]

omit [Field F] [DecidableEq F] in
/-- The two oriented batch disagreements sum to twice the game average (eq:finalbatch). -/
theorem turnJ :
    rawBatch v e M N + rawBatch (reverse v) e N M = 2 * e.rawJ M N v := by
  unfold rawBatch Geometry.rawJ
  rw [← Draw.add,← Draw.scale]
  refine Draw.cong _ fun x => ?_
  rw [← Draw.add,← Draw.scale]
  refine Draw.cong _ fun w => ?_
  have a := reversed_event (M.batch x.1) (N.line w) v
    (fun a b => e.bad x.1 x.2 b a)
  rw [a]; ring

variable (S : Scan F ι)

/-- Primary variance against the input density (eq:finalbatch). -/
def inputV := HS.tr (variance (primary S)*density v)
/-- Primary variance against the propagated density (eq:finalbatch). -/
def midV := HS.tr (variance (primary S)*tau S (density v))
/-- Original leakage against the propagated density (eq:finalbatch). -/
def midM := HS.tr (lossOp S*tau S (density v))

variable (b : Codes.Bundle F) (s : Fin 18 ↪ F)
local notation "E₀" => b.geometry s

/-- Apply the joint price to the actual losses in one orientation (eq:finalbatch). -/
theorem oriented (k : Masks F) (h : k.Fits b) :
    midM v (scan (E₀) M) + Fee.d*midV v (scan (E₀) M) +
      credit*inputV (reverse v) (scan (E₀) N) ≤
    2*qP*(E₀).rawP M N v + qJ*rawBatch v (E₀) M N := by
  have a := to_forms (final_batch ((AL).reader (scan (E₀) M)) ((BR).reader (scan (E₀) N))
    b (fun t => (BR).pvm (N.batch t)) k h (Actor.opposed _ _ _ _ Actor.apart)
      (fun t => Actor.remote _ _ _ Actor.apart (N.batch t))) v
  rw [Actor.spent_op,Actor.D_op,left_form,spent_trace,sub_mulVec,
    add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,ip_sub_r,ip_add_r,
    ip_smul_r,ip_smul_r,ip_smul_r,Actor.var_op,right_form,batch_score] at a
  unfold midM midV inputV
  apply le_sub_iff_add_le.mp
  rw [← primary_score]
  exact a

#print axioms turnP
#print axioms turnJ
#print axioms oriented
end Channel
end MIPStar.GapFormal.ScalePrice
