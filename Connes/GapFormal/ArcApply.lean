import Connes.GapFormal.ArcPush

/-! costfirst.tex. Invoke the raw decoder at every address on common enlarged spaces. -/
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

include hp hq in
/-- The two decoder bounds suffice for the pilot comparison after dilation (sec:intermediate). -/
lemma suffice (h : Enlarge.fail m n Option.isSome u ≤ 2*21^2*Wide.clash u M N)
    (k : (1-4/1000)*√(Wide.active u M N m n) ≤ √(2*Wide.clash u M N) +
      4/1000*√(Enlarge.fail m n Option.isSome u)) :
    let v := Enlarge.vec l r' u
    (miss v P+miss (reverse v) Q)/2+
      7*((predict v P (wideLine r' N)+predict (reverse v) Q (wideLine l M))/2)+
      11*Wide.clash v (wideLine l M) (wideLine r' N) ≤
    911*Wide.clash v (wideLine l M) (wideLine r' N) := by
  dsimp only
  rw [miss_grow l r' u hp hq,clash_grow,predict_grow l r' u N hp,reverse_vec,
    predict_grow r' l _ M hq]
  exact pilot_tariff (clash_nn ..) h k

/-- Find projective decoder measurements satisfying the required comparison bound
(sec:intermediate). -/
lemma found (q : Fintype.card F = 2^18) :
    ∃ (P : Projectors (Outcome F) (Fin l.n)) (Q : Projectors (Outcome F) (Fin r'.n)),
      let v := Enlarge.vec l r' u
      (miss v P+miss (reverse v) Q)/2+
        7*((predict v P (wideLine r' N)+predict (reverse v) Q (wideLine l M))/2)+
        11*Wide.clash v (wideLine l M) (wideLine r' N) ≤
      911*Wide.clash v (wideLine l M) (wideLine r' N) := by
  obtain ⟨m,n,k⟩ := Wide.decode M N q
  obtain ⟨P,hp⟩ := Enlarge.realize l m
  obtain ⟨Q,hq⟩ := Enlarge.realize r' n
  exact ⟨P,Q,suffice l r' u M N hp hq (k u).1 (k u).2⟩

#print axioms found
end MIPStar.GapFormal.ScalePrice.First.Arc
