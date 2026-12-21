import Deprecated.Connes.Phase3Small.TideMove

/-! The grouped sum of losses equals the true miss probability after
restoring the original questions and applying projective dilation. -/
namespace MIPStar.Connes.Phase3Small.Tide
open Square Weft Matrix Finset AltPort
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ ε η : ℝ}
    (D : Coast.Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Ready (w:=w) r s u c)
    (valid : u.Valid c) (paid : Coast.Paid (w:=w) r s (u.board c) 600000)

def expense (V : I → I → Bool) (A : I → M d) (T : Rect d k) (B : Obs k) :=
  ∑ a, size (A a*T*B.pick (fun b => !(V a b)))^2

theorem unpack (V : I → I → Bool) (A : I → M d) (T : Rect d k) (B : Obs k) :
    expense V A T B = ∑ a, ∑ b, if V a b then 0 else size (A a*T*B.P b)^2 := by
  refine sum_congr rfl fun a _ => ?_
  rw [Energy.cols B]
  refine sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_assoc _ (B.pick _),Obs.pick,B.at_right]
  cases V a b <;> simp [bit,size,rectHSNorm_zero]

include valid in
theorem lift (q : Weft.Trial (u.board c) T ε) (ht : size T = 1) (pos : 0 ≤ η)
    (bill : ∀ x y, y ∈ c.choices (u.source x) →
      expense (c.check (u.source x) y) (operator u q.P x) T (q.Q (Fin.castAdd t y)) ≤ (η/2)^2) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y η) := by
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (strategy valid q ht)
  refine ⟨d',k',Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,pos,?_⟩⟩⟩
  intro x y hxy a b mask _ good
  apply Square.restricted _ (div_nonneg pos (by norm_num)) a b mask good
  have z := bill (u.restore x) y (by rw [valid.covers]; exact hxy)
  rw [valid.covers,unpack] at z
  apply le_trans _ z
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  split
  · rfl
  · have w' := Dilate.rect_probability (operator u q.P (u.restore x) i)
      ((q.Q (Fin.castAdd t y)).P j)ᵀ (Trit.vec T)
    rw [transpose_transpose,show Dilate.rect (Trit.vec T) = T from rfl] at w'
    exact (hr x y i j).trans w'.symm

include D h ready valid paid
theorem recover (ht : size T = 1) :
    ∃ (D' K : ℕ) (Y : Rect D' K), size Y = 1 ∧ Nonempty (Attempt c Y (324000*δ)) := by
  apply lift valid (Coast.trial D h paid) ht (mul_nonneg (by norm_num) D.nonneg)
  intro x y v
  refine le_trans (sum_le_sum (g:=fun _ => (81000*δ)^2) ?_) ?_
  · intro a _
    apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
    apply applied D h ready valid paid x y a _ v
    intro j e
    simpa using e
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

#print axioms lift
#print axioms recover
end
end MIPStar.Connes.Phase3Small.Tide
