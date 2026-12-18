module

public import Connes.Pack.Source

@[expose] public section
/-! Pack two complementary trits as a POVM. If P gives the first
trit and Q the second, the last two effects are P₂ Q₀ P₂ and the
remainder of P₂. Only the action on the state needs to be projective. -/
namespace MIPStar.Connes.Pack

open Square
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Op (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def blend (P Q : J → Op H) : I → Op H :=
  ![P 0,P 1,P 2*Q 0*P 2,P 2-P 2*Q 0*P 2]

variable {P Q : J → Op H} {X : Op H}

omit [CompleteSpace H] in
theorem blend_sum (h : ∑ a, P a = 1) (Q : J → Op H) : ∑ a, blend P Q a = 1 := by
  rw [Fin.sum_univ_three] at h
  rw [Fin.sum_univ_four]
  change P 0 + P 1 + P 2*Q 0*P 2 + (P 2-P 2*Q 0*P 2) = 1
  rw [add_assoc,add_sub_cancel,h]

theorem below (h : ∑ a, P a = 1) (f : ∀ i, (P i).IsPositive) (i : J) : P i ≤ 1 := by
  rw [← h]
  exact Finset.single_le_sum (fun j _ => (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (f j)) (Finset.mem_univ i)

theorem sandwich {U V : Op H} (u : U.IsPositive) (v : V.IsPositive) :
    (U*V*U).IsPositive := by
  have h := v.conj_adjoint U
  rw [← ContinuousLinearMap.star_eq_adjoint,u.isSelfAdjoint] at h
  rw [mul_assoc]
  exact h

theorem remain {U V : Op H} (u : U.IsPositive) (hu : U ≤ 1) (hv : V ≤ 1) :
    (U-U*V*U).IsPositive := by
  have g := sandwich u ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
    (sub_nonneg.mpr hv))
  have h := Commute.mul_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr u)
    (sub_nonneg.mpr hu) ((Commute.one_right U).sub_right (Commute.refl U))
  rw [mul_sub,mul_one] at h
  rw [mul_sub,mul_one,sub_mul] at g
  rw [← ContinuousLinearMap.nonneg_iff_isPositive] at g ⊢
  exact sub_nonneg.mpr ((sub_nonneg.mp g).trans (sub_nonneg.mp h))

theorem blend_pos (p : ∀ i, (P i).IsPositive) (q : ∀ i, (Q i).IsPositive)
    (t : ∑ a, P a = 1) (u : ∑ a, Q a = 1) (i : I) : (blend P Q i).IsPositive := by
  fin_cases i
  · exact p _
  · exact p _
  · exact sandwich (p 2) (q 0)
  · exact remain (p 2) (below t p 2) (below u q 0)

omit [CompleteSpace H] in
theorem blend_comm (p : ∀ i, Commute (P i) X) (q : ∀ i, Commute (Q i) X)
    (i : I) : Commute (blend P Q i) X := by
  have h := ((p 2).mul_left (q 0)).mul_left (p 2)
  fin_cases i
  · exact p 0
  · exact p 1
  · exact h
  · exact (p 2).sub_left h

variable {d w : ℕ}

def join (A : Fin (d*2) → J → Op H) (x : Fin d) :=
  blend (A (pos x 0)) (A (pos x 1))

omit [CompleteSpace H] in
theorem join_sum {A : Fin (d*2) → J → Op H} (h : ∀ i, ∑ a, A i a = 1)
    (x : Fin d) : ∑ a, join A x a = 1 :=
  blend_sum (h (pos x 0)) _

theorem join_pos {A : Fin (d*2) → J → Op H} (p : ∀ i a, (A i a).IsPositive)
    (h : ∀ i, ∑ a, A i a = 1) (x : Fin d) (a : I) : (join A x a).IsPositive :=
  blend_pos (p _) (p _) (h _) (h _) a

omit [CompleteSpace H] in
theorem join_comm {A : Fin (d*2) → J → Op H} (p : ∀ i a, Commute (A i a) X)
    (x : Fin d) (a : I) : Commute (join A x a) X :=
  blend_comm (p _) (p _) a

namespace Source
variable {s : Layout d w} (L : Source s H)

def small : CoStrategy (Fin d) (Fin w) I K H where
  ψ := L.S.ψ
  norm_ψ := L.S.norm_ψ
  alice := join L.S.alice
  bob := L.S.bob
  alice_pos := join_pos L.S.alice_pos L.S.alice_sum
  bob_pos := L.S.bob_pos
  alice_sum := join_sum L.S.alice_sum
  bob_sum := L.S.bob_sum
  comm x y a b := join_comm (fun i k => L.S.comm i y k b) x a

def large : CoStrategy (Fin d) (Fin d) I I H where
  ψ := L.S.ψ
  norm_ψ := L.S.norm_ψ
  alice := join L.S.alice
  bob := join L.T.bob
  alice_pos := join_pos L.S.alice_pos L.S.alice_sum
  bob_pos := join_pos L.T.bob_pos L.T.bob_sum
  alice_sum := join_sum L.S.alice_sum
  bob_sum := join_sum L.T.bob_sum
  comm x y a b := by
    rw [← L.left]
    apply join_comm _ x a
    intro i k
    exact (join_comm (fun j l => (show Commute _ _ from L.T.comm i j k l).symm) y b).symm

#print axioms blend_pos
#print axioms large

end Source
end
end MIPStar.Connes.Pack
