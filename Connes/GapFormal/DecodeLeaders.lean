import Connes.GapFormal.DecodeAtMode

/-! costrank.tex. The first and second report weights survive in the mean ranks. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Nontrivial B] (q : Draw ι) (φ : ι → B → A) (f : ι → A) (p : Draw B)
/-- Embed two distinct right-hand outcomes in the enlarged alphabet (sec:directions). -/
scoped instance sum_size (X Y : Type) [Nontrivial Y] : Nontrivial (X ⊕ Y) := by
  obtain ⟨x,y,h⟩ := exists_pair_ne Y
  exact ⟨Sum.inr x,Sum.inr y,fun k => h (Sum.inr.inj k)⟩


/-- Sorted padded law for a single observation (sec:directions). -/
def profile (i : ι) := down (left B (p.map (φ i)).w)
/-- Mean sorted observation law (sec:directions). -/
def row := meanV q (profile φ p)

/-- The leading report mass survives in the average first rank (sec:directions). -/
lemma leader : top p ≤ row q φ p (one (A ⊕ B)) := by
  rw [← q.const (top p)]
  exact q.mono fun i => (atom_le p (φ i) (champion p.w)).trans
    (peak (left B (p.map (φ i)).w) (Sum.inl (φ i (champion p.w))))

/-- The second report mass survives up to the collision discount (sec:directions). -/
lemma deputy {d : ℝ} (h : HS.Collision q φ d) :
    (1-d)*second p ≤ row q φ p (two (A ⊕ B)) := by
  let a := champion p.w
  let b := runner p.w
  have k (i : ι) : (1-(if φ i a = φ i b then 1 else 0))*second p ≤
      profile φ p i (two (A ⊕ B)) := by
    let g := left B (p.map (φ i)).w
    by_cases e : φ i a = φ i b
    · rw [if_pos e,sub_self,zero_mul]
      change 0 ≤ g (order g (two (A ⊕ B)))
      cases order g (two (A ⊕ B)) with
      | inl x => exact (p.map (φ i)).pos x
      | inr y => exact le_rfl
    rw [if_neg e,sub_zero,one_mul]
    exact two_peak g (i:=Sum.inl (φ i a)) (j:=Sum.inl (φ i b))
      (fun r => e (Sum.inl.inj r)) ((top_ge p).trans (atom_le p (φ i) a))
      (atom_le p (φ i) b)
  have u := q.mono k
  rw [q.scale',q.sub,q.const] at u
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (h a b (ranked p.w)) _)
    (show 0 ≤ second p from p.pos _)).trans u

#print axioms leader
#print axioms deputy
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
