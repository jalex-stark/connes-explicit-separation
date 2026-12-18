module

public import Connes.Pack.Blend

@[expose] public section
/-! The inactive projection of either trit coincides on the state
with the active projection of the other. The packed POVM thus acts
there exactly as its four visible slots. -/
namespace MIPStar.Connes.Pack

open Square Trit
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {d w : ℕ} {s : Layout d w}

def piece (A : Fin (d*2) → J → Op H) (x : Fin d) (a : I) : Op H :=
  A (pos x (split 0 a)) (slot (split 1 a))

theorem apply_comm {U V : Op H} (h : U*V = V*U) (ψ : H) : U (V ψ) = V (U ψ) :=
  congrArg (fun A : Op H => A ψ) h

theorem both_bits (B : K → Op H) (s : ∑ i, B i = 1) (p : K) (ψ : H) :
    B p ψ + B (opp p) ψ = ψ := by
  rw [Fin.sum_univ_two] at s
  have h : B 0 ψ + B 1 ψ = ψ := congrArg (fun R : Op H => R ψ) s
  rcases yes_no p with rfl|rfl
  · exact h
  · exact (add_comm _ _).trans h

theorem three (P : J → Op H) (s : ∑ i, P i = 1) (ψ : H) :
    P 0 ψ + P 1 ψ + P 2 ψ = ψ := by
  rw [Fin.sum_univ_three] at s
  exact congrArg (fun R : Op H => R ψ) s

theorem joined {A B : Fin (d*2) → J → Op H} {ψ : H} (x : Fin d)
    (sa : ∀ i, ∑ a, A i a = 1) (ab : A (pos x 0) 2 ψ + A (pos x 1) 2 ψ = ψ)
    (mi : ∀ i a, A i a ψ = B i a ψ) (com : ∀ i j a b, A i a * B j b = B j b * A i a)
    (zero : ∀ i a b, a ≠ b → A i a (B i b ψ) = 0)
    (a : I) : join A x a ψ = piece A x a ψ := by
  let P := A (pos x 0)
  let Q := A (pos x 1)
  let R := B (pos x 1)
  have h : P 2 ψ = ψ - Q 2 ψ := eq_sub_of_add_eq ab
  have u : Q 0 (Q 2 ψ) = 0 := by
    unfold Q
    rw [mi _ 2]
    exact zero _ _ _ (by decide)
  have t : R 0 (Q 2 ψ) = 0 := by
    unfold Q R
    rw [← apply_comm (com _ _ _ _)]
    exact zero _ _ _ (by decide)
  have key : P 2 (Q 0 (P 2 ψ)) = Q 0 ψ := by
    have m : Q 0 ψ = R 0 ψ := mi _ _
    have k : P 2 (R 0 ψ) = R 0 (P 2 ψ) := apply_comm (com _ _ _ _) _
    rw [h,map_sub,u,sub_zero,m,k,h,map_sub,t,sub_zero]
  fin_cases a
  · rfl
  · rfl
  · exact key
  · change P 2 ψ - P 2 (Q 0 (P 2 ψ)) = Q 1 ψ
    rw [key,h]
    have v : Q 0 ψ + Q 1 ψ + Q 2 ψ = ψ := three Q (sa _) ψ
    rw [← eq_sub_of_add_eq v]
    abel

variable [CompleteSpace H]
namespace Source
variable (L : Source s H)

theorem mirror (i : Fin (d*2)) (a : J) : L.S.alice i a L.S.ψ = L.T.bob i a L.S.ψ := by
  rw [← L.left,← L.same]
  exact Sync.mirror L.T L.copies i a

theorem cross (i j : Fin (d*2)) (a b : J) :
    L.S.alice i a*L.T.bob j b = L.T.bob j b*L.S.alice i a := by
  rw [← L.left]
  exact L.T.comm i j a b

theorem zero (i : Fin (d*2)) (a b : J) (h : a ≠ b) :
    L.S.alice i a (L.T.bob i b L.S.ψ) = 0 := by
  rw [← L.left,← L.same]
  exact L.copies i a b h

theorem zero_swap (i : Fin (d*2)) (a b : J) (h : a ≠ b) :
    L.T.bob i a (L.S.alice i b L.S.ψ) = 0 := by
  rw [← apply_comm (L.cross _ _ _ _)]
  exact L.zero _ _ _ h.symm

theorem inactive (i : Fin (d*2)) :
    L.S.alice i 2 L.S.ψ = L.S.bob (s i).key.1 (opp (s i).key.2) L.S.ψ := by
  let B := L.S.bob (s i).key.1
  let k := (s i).key.2
  have z : L.S.alice i 2 (B k L.S.ψ) = 0 :=
    L.ok _ (Clip.first s i) _ _ (by simp [Clip.primary,k])
  have h (a : J) (ha : a ≠ 2) : L.S.alice i a (B (opp k) L.S.ψ) = 0 :=
    L.ok _ (Clip.first s i) _ _ (by simp [Clip.primary,diff,ha,k])
  have r := three _ (L.S.alice_sum i) (B (opp k) L.S.ψ)
  rw [h 0 (by decide),h 1 (by decide),zero_add,zero_add] at r
  calc
    _ = L.S.alice i 2 (B k L.S.ψ + B (opp k) L.S.ψ) := by
      rw [both_bits B (L.S.bob_sum _)]
    _ = _ := by rw [map_add,z,zero_add]; exact r

variable (g : paired s = true)
include g

theorem complement (x : Fin d) :
    L.S.alice (pos x 0) 2 L.S.ψ + L.S.alice (pos x 1) 2 L.S.ψ = L.S.ψ := by
  rw [L.inactive,L.inactive,pair_key g,pair_key g]
  exact both_bits _ (L.S.bob_sum (main s x)) 1 _

def vector (L : Source s H) (x : Fin d) (a : I) := piece L.S.alice x a L.S.ψ

theorem left_vec (x : Fin d) (a : I) :
    join L.S.alice x a L.S.ψ = L.vector x a :=
  joined x L.S.alice_sum (L.complement g x) L.mirror L.cross L.zero a

theorem right_vec (x : Fin d) (a : I) :
    join L.T.bob x a L.S.ψ = L.vector x a := by
  have k := L.complement g x
  rw [L.mirror,L.mirror] at k
  have r := joined x L.T.bob_sum k (fun i j => (L.mirror i j).symm)
    (fun i j a b => (L.cross j i b a).symm) L.zero_swap a
  exact r.trans (L.mirror _ _).symm

#print axioms left_vec
#print axioms right_vec

end Source
end
end MIPStar.Connes.Pack
