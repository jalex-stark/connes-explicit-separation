import Connes.GapFormal.DirectionalCost

/-! Dinur/paper/costweighted.tex eq:finalbatch. The coefficient
Fee.qJ is for rawJ. In terms of d_J² it is divided by two. -/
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

/-- Average input variance over the two orientations (eq:finalbatch). -/
def vBar := (inputV v (scan e M)+inputV (reverse v) (scan e N))/2
/-- Average propagated variance over the two orientations (eq:finalbatch). -/
def cBar := (midV v (scan e M)+midV (reverse v) (scan e N))/2
/-- Average propagated leakage over the two orientations (eq:finalbatch). -/
def mBar := (midM v (scan e M)+midM (reverse v) (scan e N))/2

/-- Ordinary disagreement bounds the mean input variance (eq:finalbatch). -/
theorem variance_cap : vBar v e M N ≤ e.rawP M N v := by
  have a := to_forms (meanGap_pos (scan e M) (scan e N)) v
  simp only [zero_mulVec,show ip v 0 = 0 by simp [ip]] at a
  change 0 ≤ gapCost v (scan e M) (scan e N) at a
  unfold vBar
  linarith only [a,discrepancy v e M N]

variable (b : Codes.Bundle F) (s : Fin 18 ↪ F)
local notation "E₀" => b.geometry s

/-- Average the two price inequalities in the squared distance convention (eq:finalbatch). -/
theorem averaged_price (k : Masks F) (h : k.Fits b) :
    mBar v (E₀) M N + Fee.d*cBar v (E₀) M N + credit*vBar v (E₀) M N ≤
    qP*(2*(E₀).rawP M N v) + (qJ/2)*(2*(E₀).rawJ M N v) := by
  have a := oriented v M N b s k h
  have c := oriented (reverse v) N M b s k h
  rw [turnP,show reverse (reverse v) = v from rfl] at c
  rw [← turnJ]
  unfold mBar cBar vBar
  linarith only [a,c]

#print axioms variance_cap
#print axioms averaged_price
end Channel
end MIPStar.GapFormal.ScalePrice
