import Connes.GapFormal.OptimalPOVM

/-! Dinur/paper/costdecode.tex sec:label. Jensen in a positive
matrix weight, and the sum bound for grouped predictions. -/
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
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Jensen inequality for a sandwich with a fixed positive weight (sec:label). -/
lemma weighted_jensen (p : Draw A) (X : A → Op ι) (h : ∀ a, (X a)ᴴ = X a)
    {E : Op ι} (k : 0 ≤ E) :
    mix p.w X * E * mix p.w X ≤ mix p.w (fun a => X a * E * X a) := by
  have g : Bridge.gram (mix p.w (fun a => root k*X a)) ≤
      mix p.w (fun a => Bridge.gram (root k * X a)) :=
    gram_mean p.w p.pos p.total _
  simp only [m_left,Bridge.gram,conjTranspose_mul,root_star,h,m_herm p X h,
    Matrix.mul_assoc,← Matrix.mul_assoc (root k) (root k),root_sq] at g
  simpa only [Matrix.mul_assoc] using g

omit [DecidableEq ι] in
/-- A Hermitian sandwich preserves an operator inequality (sec:label). -/
lemma sandwich_le {U V : Op ι} (e : U ≤ V) {X : Op ι} (h : Xᴴ = X) :
    X * U * X ≤ X * V * X := by simpa only [h] using push_le e X

/-- Group outcomes by prediction and bound each grouped effect by the identity (sec:label). -/
lemma discard (E : A → Op ι) (h : ∀ a, 0 ≤ E a) (k : ∑ a, E a ≤ 1)
    (X : B → Op ι) (e : ∀ b, (X b)ᴴ = X b) (f : A → B) :
    ∑ a, X (f a) * E a * X (f a) ≤ ∑ b, (X b)^2 := by
  refine le_trans (b:=∑ a, ∑ b, X b * E a * X b) ?_ ?_
  · refine sum_le_sum fun a _ => single_le_sum (f:=fun b => X b*E a*X b)
      (fun b _ => self_nn (h a) (e b)) (mem_univ _)
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  exact (sandwich_le k (e b)).trans_eq (by rw [Matrix.mul_one,pow_two])

#print axioms weighted_jensen
#print axioms discard
end Grove
end MIPStar.GapFormal.ScalePrice
