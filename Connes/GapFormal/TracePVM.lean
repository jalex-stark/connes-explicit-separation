import Connes.GapFormal.TraceOrder

/-! Dinur/paper/costcoherent.tex eq:coherent. Resolve the squared
Hilbert-Schmidt norm on either side, including after grouping outcomes. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Connes.Dinur.BridgeHybrid Connes.Dinur.BridgePath

variable {P A : Type} [Fintype P] [DecidableEq ι] (C : Projectors P ι)

/-- Each effect of a projective measurement is an orthogonal projection (eq:coherent). -/
lemma orth (p : P) : Orth (C.E p) := ⟨proj_star C p,C.proj p⟩

omit [DecidableEq ι] in
/-- Trace formula for energy after a left projection (eq:coherent). -/
lemma square_left {E : Op ι} (h : Orth E) (X : Matrix ι κ ℂ) :
    sqF (E*X) = tr (Xᴴ*E*X) := by
  rw [sqF,dot,conjTranspose_mul,h.star,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ E,h.sq]

omit [DecidableEq ι] in
/-- Trace formula for energy after a right projection (eq:coherent). -/
lemma square_right {E : Op ι} (h : Orth E) (X : Matrix κ ι ℂ) :
    sqF (X*E) = tr (X*E*Xᴴ) := by
  rw [← adj,conjTranspose_mul,h.star,square_left h,conjTranspose_conjTranspose]

/-- Resolve the Hilbert–Schmidt energy over all left outcomes (eq:coherent). -/
theorem resolve_l (X : Matrix ι κ ℂ) :
    ∑ p, sqF (C.E p*X) = sqF X := by
  simp only [square_left (orth C _),← tr_sum,← Matrix.sum_mul,← Matrix.mul_sum,
    C.sum,Matrix.mul_one]
  rfl

/-- Resolve the Hilbert–Schmidt energy over all right outcomes (eq:coherent). -/
theorem resolve_r (X : Matrix κ ι ℂ) :
    ∑ p, sqF (X*C.E p) = sqF X := by
  have h := resolve_l C Xᴴ
  rw [adj] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun p _ => by rw [← adj (X*C.E p),conjTranspose_mul,proj_star]

variable [Fintype A] [DecidableEq A] (f : P → A) (a : A)

/-- A grouped left outcome accumulates the fine energies in its fiber (eq:coherent). -/
lemma group_l (X : Matrix ι κ ℂ) :
    sqF ((BridgeHybrid.group C f).E a*X) =
      ∑ p, if f p = a then sqF (C.E p*X) else 0 := by
  rw [square_left (orth _ _)]
  simp only [BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul,tr_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact (square_left (orth C i) _).symm
  · simp [tr]

/-- A grouped right outcome accumulates the fine energies in its fiber (eq:coherent). -/
lemma group_r (X : Matrix κ ι ℂ) :
    sqF (X*(BridgeHybrid.group C f).E a) =
      ∑ p, if f p = a then sqF (X*C.E p) else 0 := by
  rw [square_right (orth _ _)]
  simp only [BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul,tr_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact (square_right (orth C i) _).symm
  · simp [tr]

#print axioms resolve_l
#print axioms resolve_r
#print axioms group_l
#print axioms group_r
end MIPStar.GapFormal.HS
