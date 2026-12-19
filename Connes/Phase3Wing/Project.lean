import Connes.Pack.Game
import Connes.SquareScore

/-! Deterministically project an arbitrary four-answer strategy to a
Clip strategy. The loss of the whole answer fiber is charged to one
question pair, without a factor for the number of raw outcomes. -/
namespace MIPStar.Connes.Pack

open Matrix Square Finset
open scoped Kronecker ComplexOrder
noncomputable section

variable {d w b r m n : ℕ} {ι κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def merge (P : POVM (Fin m) ι) (f : Fin m → Fin n) : POVM (Fin n) ι where
  E j := ∑ i ∈ univ.filter (fun i => f i = j), P.E i
  posSemidef _ := posSemidef_sum _ (fun i _ => P.posSemidef i)
  sum_eq_one := by
    simp only [sum_filter]
    rw [sum_comm]
    simp [P.sum_eq_one]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem kron_sum_left (V : Matrix κ κ ℂ) (P : Fin m → Matrix ι ι ℂ) (U : Finset (Fin m)) :
    (∑ i ∈ U, P i) ⊗ₖ V = ∑ i ∈ U, P i ⊗ₖ V := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem kron_sum_right (V : Matrix ι ι ℂ) (P : Fin m → Matrix κ κ ℂ) (U : Finset (Fin m)) :
    V ⊗ₖ (∑ i ∈ U, P i) = ∑ i ∈ U, V ⊗ₖ P i := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

abbrev Spec (d b r : ℕ) := FiniteSpec d b 4 r (Fin d) (Fin b)

/-- Bob can also answer a smaller question set by a deterministic readout. -/
structure Reading (s : Layout d w) (D : Spec d b r) where
  y : Fin w → Fin b
  answer : Fin w → Fin r → K
  onto : ∀ z t, ∃ j, answer z j = t
  bad : ∀ h ∈ Clip.rules s, ∀ i j,
    h.accept (fold (branch h.x) i) (answer h.y j) = false →
      (place h.x,y h.y) ∈ D.pairs ∧ D.test (place h.x) (y h.y) i j = false

def rectRead (s : Layout d w) : Reading s (sheet s) where
  y := id
  answer _ := id
  onto _ t := ⟨t,rfl⟩
  bad _ h _ _ e := rect_bad _ h e

namespace Reading
variable {s : Layout d w} {D : Spec d b r} (v : Reading s D)
  (S : QStrategy (Fin d) (Fin b) I (Fin r) ι κ)

def simulate : QStrategy (Fin (d*2)) (Fin w) J K ι κ :=
  ⟨S.ψ,S.norm_ψ,fun i => merge (S.alice (D.x (place i))) (fold (branch i)),
    fun j => merge (S.bob (D.y (v.y j))) (v.answer j)⟩

theorem simulated (i : Fin (d*2)) (j : Fin w) (a : J) (t : K) :
    (v.simulate S).corr i j a t =
      ∑ u ∈ univ.filter (fun u => fold (branch i) u = a),
        ∑ k ∈ univ.filter (fun k => v.answer j k = t),
          S.corr (D.x (place i)) (D.y (v.y j)) u k := by
  simp only [QStrategy.corr,simulate,merge,kron_sum_left,kron_sum_right,sum_mulVec,
    dotProduct_sum,Complex.re_sum]
  exact sum_comm

theorem event {q : Clip.Check (d*2) w} (h : q ∈ Clip.rules s)
    {a : J} {t : K} (e : q.accept a t = false) :
    (v.simulate S).corr q.x q.y a t ≤
      D.pairs.length * (1-D.played.winProb S.corr) := by
  obtain ⟨u,rfl⟩ := fold_surj (branch q.x) a
  obtain ⟨k,rfl⟩ := v.onto q.y t
  have hq := (v.bad _ h _ _ e).1
  let x := D.x (place q.x)
  let y := D.y (v.y q.y)
  have hp := S.corr_isProb
  have total : 0 < D.played.total := by
    rw [D.total]
    exact_mod_cast List.length_pos_of_mem hq
  have z := at_le (fun i j => mul_nonneg (D.played.μ_nonneg i j)
      (miss_nonneg (G := D.played) hp i j)) x y
  rw [all_misses total.ne' hp,Game.μ,div_mul_eq_mul_div,div_le_iff₀ total,
    mul_comm _ D.played.total,D.total] at z
  apply le_trans _ ((le_mul_of_one_le_left (miss_nonneg (G := D.played) hp x y)
    (D.one_le _ _ hq)).trans z)
  rw [simulated,missProb,sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  next a =>
    rw [sum_filter]
    refine sum_le_sum fun j _ => ?_
    split
    next b =>
      have bad : D.played.V x y i j = false := by
        rw [Bool.eq_false_iff]
        intro g
        have q' := (v.bad _ h i j (by rw [a,b,e])).2
        exact Bool.false_ne_true (q'.symm.trans ((D.win _ _ _ _).mp g).2)
      rw [if_neg (Bool.eq_false_iff.mp bad)]
    next => exact ite_nonneg le_rfl (hp.nonneg _ _ _ _)
  next => exact sum_nonneg fun j _ => ite_nonneg le_rfl (hp.nonneg _ _ _ _)

#print axioms event

end Reading
end
end MIPStar.Connes.Pack
