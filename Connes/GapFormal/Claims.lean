import Connes.GapFormal.ResolvedRoot

/-! Dinur/paper/costcoherent.tex eq:coherentcost. The public fields are
the incoming sum and outgoing evaluation, along with a hash of the report. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open ScalePrice Real

variable {P F Z H B G : Type} [DecidableEq F] [Fintype Z] [Fintype G]
  (s : P → F) (v : Z → P → F) (ok : G → Bool) (t : G → P)
  {μ : Draw Z} {δ : ℝ}

/-- Fields before appending the hash (eq:coherentcost). -/
def fields (z : Z) (p : P) := (s p,v z p)

/-- Decoder success and a wrong incoming claim (eq:coherentcost). -/
def incoming (x : F) (u : G) := ok u && decide (s (t u) ≠ x)

/-- Additionally, the outgoing claim is correct (eq:coherentcost). -/
def returned (z : Z) (a : F × F) (u : G) :=
  incoming s ok t a.1 u && decide (v z (t u) = a.2)

omit [Fintype G] in
/-- Adding the incoming sum cannot increase the challenge collision probability
(eq:coherentcost). -/
theorem Collision.fields (e : Collision μ v δ) :
    Collision μ (HS.fields s v) δ := by
  intro i j h
  refine le_trans (μ.mono ?_) (e i j h)
  intro z
  simp only [HS.fields,Prod.mk.injEq]
  by_cases h' : v z i = v z j <;> simp [h']
  split <;> norm_num

variable [DecidableEq ι] (K : Projectors G ι)

/-- Returning correctly from a different incoming sum requires a collision (eq:coherentcost). -/
theorem Collision.on_return (e : Collision μ v δ) :
    OneHit μ (HS.fields s v)
      (fun z j => BridgeWalsh.select K (returned s v ok t z j))
      (fun i => BridgeWalsh.select K (incoming s ok t (s i))) δ := by
  apply selected_root K (HS.fields s v) (returned s v ok t)
    (fun i => incoming s ok t (s i))
  · intro i w z h
    exact (Bool.and_eq_true _ _ |>.mp h).1
  · intro i w h
    have hp := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
    have he : t w ≠ i := fun hi => hp (congrArg s hi)
    simpa only [returned,HS.fields,h,Bool.true_and,decide_eq_true_eq] using e (t w) i he

variable [Fintype P] [DecidableEq P] [Fintype F] [Fintype H] [Fintype B]
  [DecidableEq B] [DecidableEq κ] {ν : Draw H} {g : H → P → B}
  (C : Projectors P ι) (D : Z × H → Projectors ((F × F) × B) κ)

/-- Projection onto successful outcomes disagreeing with the incoming claim (eq:coherentcost). -/
def early (s : P → F) (ok : G → Bool) (t : G → P) (K : Projectors G ι)
    (a : (F × F) × B) := BridgeWalsh.select K (incoming s ok t a.1.1)

/-- Projection onto successful outcomes with wrong incoming and correct outgoing claims
(eq:coherentcost). -/
def repair (s : P → F) (v : Z → P → F) (ok : G → Bool) (t : G → P)
    (K : Projectors G ι) (z : Z) (a : F × F) :=
  BridgeWalsh.select K (returned s v ok t z a)

/-- Root count for distinct report polynomials and a separate bound for the hash are the only two
collision inputs. No condition on how the full measurement depends on either seed
(eq:coherentcost). -/
theorem Collision.claims (Y : Matrix κ ι ℂ)
    (hf : Collision μ v W.rootError) (hg : Collision ν g W.collision) :
    √((μ.product ν).E (corrected C D (HS.fields s v) g (repair s v ok t K) Y)) ≤
      √W.rootError*√(prior Y D (μ.product ν) (fun _ => early s ok t K))+
      W.packed*√(lost C Y D (μ.product ν) (jointLabel (HS.fields s v) g)) :=
  (hf.on_return s v ok t K).packed C D Y (hf.fields s v) hg
    (fun _ _ => choose_orth _ _) (fun _ _ => choose_orth _ _)
    (fun _ _ => rfl) (fun _ => choose_orth _ _)

#print axioms Collision.fields
#print axioms Collision.on_return
#print axioms Collision.claims
end MIPStar.GapFormal.HS
