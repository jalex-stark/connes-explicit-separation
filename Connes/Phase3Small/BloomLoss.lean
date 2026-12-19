import Connes.Phase3Small.BloomGate

namespace MIPStar.Connes.Phase3Small.Bloom
open Square Matrix Weft Phase3Weft Finset AltPort
open Win (sign)
open Harbor (Rates alice bob)
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
  {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
  {j : Job l m t} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

def Test (V : I → I → Bool) (i : J) (p : Bool) :=
  ∀ a b, V a b = false → sign a i = decide ((!(sign b 0)) = p)
instance (V : I → I → Bool) (i : J) (p : Bool) :
    Decidable (Test V i p) := by unfold Test; infer_instance

set_option maxHeartbeats 1800000 in
theorem basic (e : Tested (w:=w) τ r s u c j)
    (P : Fin l → Obs d) (h : P j.witness = alice D j.witness)
    (V : I → I → Bool) (v : Test V j.axis j.side) :
    (∑ a, ∑ b, if V a b then 0 else entry u P (.inl j.witness) a T
      (read (bob D (Fin.castAdd t j.column)) (bob D j.replacement) true b)) ≤
      (580000*δ)^2 := by
  have p := pass D e
  rw [← h] at p
  let Q := bob D (Fin.castAdd t j.column)
  let R := bob D j.replacement
  have f (b : I) : (∑ a, if V a b then 0 else
      entry u P (.inl j.witness) a T (read Q R true b)) ≤
      (Bud.rate true (sign (swap b) 0)*(5/2*δ))^2 := by
    have y := p (swap b)
    rw [event,right] at y
    refine le_trans ?_ (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) y 2)
    rw [Matrix.mul_assoc,part_energy]
    refine sum_le_sum fun a _ => ?_
    cases r : V a b
    · simp only [Bool.false_eq_true,if_false,entry,operator,flipped,Sum.elim_inl,
        v _ _ r,if_true,Matrix.mul_assoc,read,Q,R]
      ring_nf; exact le_rfl
    · simp only [if_true]
      split <;> positivity
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) fun b _ => f b).trans
  rw [Equiv.sum_comp swap (fun b => (Bud.rate true (sign b 0)*(5/2*δ))^2),Bud.charge]
  linarith only [sq_nonneg δ]

#print axioms basic
end MIPStar.Connes.Phase3Small.Bloom
