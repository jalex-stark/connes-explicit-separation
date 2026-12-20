import Connes.GapFormal.ArcView

/-! costfirst.tex. Dilation preserves active disagreement and decoder failure. -/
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
open Enlarge
variable (l : Dilation (Outcome F) ι ι) (r' : Dilation (Outcome F) κ κ)

variable (u : ι × κ → ℂ) (M : Line F ι) (N : Line F κ)
  {m : POVM (Outcome F) ι} {n : POVM (Outcome F) κ}
  {P : Projectors (Outcome F) (Fin l.n)} {Q : Projectors (Outcome F) (Fin r'.n)}
  (hp : Pull l m P) (hq : Pull r' n Q)

include hp in
/-- Dilation of the decoder preserves active prediction error (sec:intermediate). -/
lemma predict_grow :
    predict (Enlarge.vec l r' u) P (wideLine r' N) = Wide.predict u N m := by
  apply Draw.cong
  intro x
  apply Draw.cong
  intro d
  simp only [see,err,event,Fintype.sum_option,Stack.disagree,Option.isSome_none,
    Option.isSome_some,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,
    sum_const_zero,zero_add,decide_eq_true_eq,Enlarge.vec,wideLine,pair_factor,compress]
  simp only [show ∀ i, l.Wᴴ*P.E i*l.W = m.E i from hp,read,label,Option.getD_some]

include hp hq in
/-- The two projective failure costs recover the original mean decoder failure
(sec:intermediate). -/
lemma miss_grow :
    (miss (Enlarge.vec l r' u) P+miss (reverse (Enlarge.vec l r' u)) Q)/2 =
      Enlarge.fail m n Option.isSome u := by
  rw [← miss_reverse _ P Q]
  exact Enlarge.fail_eq Option.isSome u hp hq

#print axioms predict_grow
#print axioms miss_grow
end MIPStar.GapFormal.ScalePrice.First.Arc
