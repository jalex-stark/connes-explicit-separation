import Connes.GapFormal.EnlargeLedger

/-! Dinur/paper/costdecode.tex eq:target. State failure and successful
disagreement using general effects on the original Hilbert spaces. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Enlarge
open BridgePath
variable {ι κ L D X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype L] [Fintype D] [Fintype X]
    (l : Dilation L ι ι) (r : Dilation L κ κ)

variable (M : POVM L ι) (N : POVM L κ) (s : L → Bool) (u : ι × κ → ℂ)

/-- Sum the effects of all failed decoder outcomes (eq:target). -/
def stop := ∑ i, if !(s i) then M.E i else 0

/-- Average decoder rejection on the two original spaces (eq:target). -/
def fail := (pair u (stop M s) 1+pair u 1 (stop N s))/2

/-- Compression condition for a projective realization of a decoder POVM (eq:target). -/
def Pull (P : Projectors L (Fin l.n)) := ∀ i, l.Wᴴ*P.E i*l.W = M.E i

/-- Realize a decoder on the fixed dilation space (eq:target). -/
theorem realize : ∃ P, Pull l M P := by
  obtain ⟨P,h⟩ := l.refine 1 M.E (fun i => (M.posSemidef i).nonneg)
    (by rw [M.sum_eq_one,Bridge.gram,conjTranspose_one,Matrix.one_mul])
  exact ⟨P,by simpa only [Pull,Matrix.mul_one] using h⟩

variable {l r M N}
  {P : Projectors L (Fin l.n)} {Q : Projectors L (Fin r.n)}
  (hp : Pull l M P) (hq : Pull r N Q)

include hp in
/-- Compressing the dilated failure projection gives the sum of failed effects (eq:target). -/
lemma Pull.stop_eq : l.Wᴴ*Decoder.failure P s*l.W = stop M s := by
  simp only [Decoder.failure,BridgeWalsh.select,Matrix.mul_sum,Matrix.sum_mul,stop]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact hp i
  · rw [Matrix.mul_zero,Matrix.zero_mul]

include hp hq in
/-- Dilated failure energies equal the original POVM failure mass (eq:target). -/
lemma fail_eq :
    (N₂ (Decoder.failL P s *ᵥ vec l r u)+N₂ (Decoder.failR Q s *ᵥ vec l r u))/2 =
    fail M N s u := by
  rw [(Decoder.left_orth P s).energy,(Decoder.right_orth Q s).energy]
  change (pair (vec l r u) (Decoder.failure P s) 1+
    pair (vec l r u) 1 (Decoder.failure Q s))/2 = _
  rw [vec,pair_factor,pair_factor,Pull.stop_eq _ hp,Pull.stop_eq _ hq,
    Matrix.mul_one,Matrix.mul_one,l.iso,r.iso]
  rfl

variable {F : Type} [Fintype F] [DecidableEq F] [DecidableEq D]
  (b : D) (A : Lens D ι) (B : Lens D κ) (f : L → F) (g : D → F)

/-- Successful left decoder disagreement with a right report (eq:target). -/
def wrongL := ∑ i, ∑ j, if Stack.disagree s (fun _ => true) f g i j then
  pair u (M.E i) (B.E j) else 0

/-- Successful right decoder disagreement with a left report (eq:target). -/
def wrongR := ∑ i, ∑ j, if Stack.disagree (fun _ => true) s g f i j then
  pair u (A.E i) (N.E j) else 0

include hp in
/-- Transfer left success disagreement back through the dilation (eq:target). -/
theorem wrong_left (r : Dilation L κ κ) :
    N₂ (Stack.mismatch P (extend r b B).toProjectors s (fun _ => true) f g *ᵥ vec l r u) =
    wrongL (M:=M) s u B f g := by
  simp only [Stack.mismatch_event,event,vec,pair_factor,compressed,show
    ∀ i, l.Wᴴ*P.E i*l.W = M.E i from hp,wrongL]

include hq in
/-- Transfer right success disagreement back through the dilation (eq:target). -/
theorem wrong_right (l : Dilation L ι ι) :
    N₂ (Stack.mismatch (extend l b A).toProjectors Q (fun _ => true) s g f *ᵥ vec l r u) =
    wrongR (N:=N) s u A f g := by
  simp only [Stack.mismatch_event,event,vec,pair_factor,compressed,show
    ∀ i, r.Wᴴ*Q.E i*r.W = N.E i from hq,wrongR]

end Enlarge
#print axioms Enlarge.realize
#print axioms Enlarge.fail_eq
#print axioms Enlarge.wrong_left
#print axioms Enlarge.wrong_right
end MIPStar.GapFormal.ScalePrice
