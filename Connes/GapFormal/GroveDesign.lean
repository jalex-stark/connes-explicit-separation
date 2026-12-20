import Connes.GapFormal.ActiveCloud
import Connes.GapFormal.ConditionalCut

/-! Dinur/paper/costdirections.tex and costdecode.tex. Exactly the
degree-14 dichotomy for legal labels under the chosen chart. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable [DecidableEq F]

/-- Incidence data and the dichotomy between perfect and sparse label matches (sec:directions). -/
structure Design (e : Geometry F) (f : A → Point F → F) : Prop where
  lines : e.lines = through c
  rare : ∀ a w b,
    let x := fun t => point c w t
    let p := rate (Draw.uniform F) (fun t => decide (e.scalar (x t) b = f a (x t)))
    p ≤ h ∨ p = 1

open Codes
variable (b : Bundle F) (s : Fin 18 ↪ F)

/-- Read the point prediction from a successful legal label (sec:directions). -/
def report (a : Label F) := reading s (some a)

/-- The actual chart and line protocol satisfy the match dichotomy (sec:directions). -/
theorem design (q : Fintype.card F = 2^18) :
    Design (chart s) (b.geometry s) (report s) := by
  refine ⟨rfl,?_⟩
  intro a w y
  dsimp only
  have r (t : F) :
      report s a (point (chart s) w t) = evalAt (n:=14) t (answer (some a) w) := by
    rw [report,reading,point,LinearEquiv.apply_symm_apply,predicts]
  have g (t : F) :
      (b.geometry s).scalar (point (chart s) w t) y = evalAt (n:=14) t y := by
    simp only [Bundle.geometry,Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  simp only [rate,r,g,decide_eq_true_eq]
  by_cases e : y = answer (some a) w
  · right; simp only [e,if_true,Draw.const]
  left
  have z := Wire.collision 14 y (answer (some a) w) e
  rw [q] at z
  simpa only [Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^18 = 262144 by norm_num] using z

#print axioms design
end Grove
end MIPStar.GapFormal.ScalePrice
