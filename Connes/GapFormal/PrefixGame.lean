import Connes.GapFormal.ClaimCover

/-! Dinur/paper/costdirect.tex eq:Efull. A conditional stage with
the original decoder and ungrouped full outputs. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real ScalePrice
variable {P F Z H B G L : Type} [Fintype P] [DecidableEq P] [Fintype F]
  [DecidableEq F] [Fintype Z] [Fintype H] [Fintype B] [DecidableEq B]
  [Fintype G] [Fintype L] [DecidableEq ι] [DecidableEq κ]
  (s : P → F) (v : Z → P → F) (ok : G → Bool) (t : G → P)
  (K : Projectors G ι) (C : Projectors P ι) (D : Z × H → Projectors L κ)
  {μ : Draw Z} {ν : Draw H} {g : H → P → B}
  (a : Z × H → L → (F × F) × B) (V : Z × H → Matrix κ ι ℂ)

/-- After fixing the prefix, transfer the measured comparison cost to the event of an actual
correction on the full vector (eq:Efull). -/
theorem Collision.prefix_estimate (Y : Matrix κ ι ℂ) {T : ℝ} (ht : 0 ≤ T)
    (x : Z × H → ℝ) (hf : Collision μ v W.rootError) (hg : Collision ν g W.collision)
    (h : ∀ z, HandOff (coarse (D z) (a z)) (coarse C (jointLabel (HS.fields s v) g z))
      Y (V z) T (x z)) :
    √((μ.product ν).E fun z => mass (D z) K (V z)
      (fixes ok (fun l => (a z l).1.1) (fun l => (a z l).1.2)
        (fun w => s (t w)) (fun w => v z.1 (t w)))) ≤
    W.stageFee T*√((μ.product ν).E x)+
    √W.rootError*√((μ.product ν).E fun z => mass (D z) K (V z)
      (fails ok (fun l => (a z l).1.1) (fun w => s (t w)))) := by
  let R := fun (z : Z × H) (j : (F × F) × B) => repair s v ok t K z.1 j.1
  let U := fun (_ : Z × H) => early (B:=B) s ok t K
  let D' := fun z => coarse (D z) (a z)
  have he := hf.claims s v ok t K C D' Y hg
  have hc := HandOff.cost (μ.product ν) h (R:=R) (U:=U)
    (fun _ _ => choose_orth _ _) (fun _ _ => choose_orth _ _) ht he
  have hr (z) : frame (D' z) (V z) (R z) = mass (D z) K (V z)
      (fixes ok (fun l => (a z l).1.1) (fun l => (a z l).1.2)
        (fun w => s (t w)) (fun w => v z.1 (t w))) :=
    frame_event (D z) K (V z) (a z)
      (fun j => returned s v ok t z.1 j.1)
  have hu (z) : frame (D' z) (V z) (U z) = mass (D z) K (V z)
      (fails ok (fun l => (a z l).1.1) (fun w => s (t w))) :=
    frame_event (D z) K (V z) (a z) (fun j => incoming s ok t j.1.1)
  unfold D' at hr hu
  simpa only [hr,hu] using hc

#print axioms Collision.prefix_estimate
end MIPStar.GapFormal.HS
