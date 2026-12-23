import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.Dense
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Uses

/-! Exponential potential for the orbit construction. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Real

lemma small_exp {x : ℝ} (h : 0 ≤ x) (k : x ≤ 20) : exp (x/200) ≤ 1+x/180 := by
  have u := add_one_le_exp (-(x/200))
  rw [exp_neg] at u
  apply le_of_mul_le_mul_left _ (show 0 < -(x/200)+1 by linarith only [k])
  refine (mul_le_mul_of_nonneg_right u (exp_pos _).le).trans ?_
  rw [inv_mul_cancel₀ (exp_pos _).ne']
  linarith only [mul_nonneg h (sub_nonneg.mpr k)]

lemma limit_r {S : Finset Family} (hs : S ⊆ pool) (hd : 85*pool.card ≤ 100*S.card)
    {r : Family} (hr : r ∈ tests) :
    (∑ s ∈ S, (hits r s:ℝ))/180 ≤ S.card*((cap r:ℝ)-1/10)/200 := by
  have hm := limit hs hd hr
  have n := Nat.cast_nonneg (α:=ℝ) S.card
  by_cases k : r.card = 2
  · rw [if_pos k] at hm
    have h : 10*(∑ s ∈ S, (hits r s:ℝ)) ≤ 71*S.card := by exact_mod_cast hm
    rw [cap,if_pos k]
    push_cast
    linarith only [h,n]
  · rw [if_neg k] at hm
    have h : 10*(∑ s ∈ S, (hits r s:ℝ)) ≤ 6*S.card := by exact_mod_cast hm
    rw [cap,if_neg k]
    push_cast
    linarith only [h,n]

theorem average {S : Finset Family} (hs : S ⊆ pool) (hd : 85*pool.card ≤ 100*S.card)
    {r : Family} (hr : r ∈ tests) :
    (∑ s ∈ S, exp ((hits r s:ℝ)/200)) ≤ S.card*exp (((cap r:ℝ)-1/10)/200) := by
  have ne : r.Nonempty := card_pos.mp (by have h := test_eq.mp hr; omega)
  refine le_trans (sum_le_sum fun s h => small_exp (Nat.cast_nonneg (hits r s))
    (by exact_mod_cast hits_le ne (hs h))) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
  linarith only [limit_r hs hd hr]

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Choose one acceptable orbit with nonincreasing total potential. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Real
variable {n : ℕ}

def charge (I : Fin n → Family) (r : Family) :=
  exp (((↑(∑ j, hits r (I j)):ℝ)-n*((cap r:ℝ)-1/10))/200)

def cost (I : Fin n → Family) := ∑ r ∈ tests, charge I r

lemma update (I : Fin n → Family) {S : Finset Family} (hs : S ⊆ pool)
    (hd : 85*pool.card ≤ 100*S.card) {r : Family} (hr : r ∈ tests) :
    ∑ s ∈ S, charge (Fin.cons s I) r ≤ S.card*charge I r := by
  let k := (((↑(∑ j, hits r (I j)):ℝ)-(n+1:ℝ)*((cap r:ℝ)-1/10))/200)
  have e (s : Family) : charge (Fin.cons s I) r = exp ((hits r s:ℝ)/200)*exp k := by
    rw [charge,Fin.sum_univ_succ,← exp_add]
    congr 1
    simp only [Fin.cons_zero,Fin.cons_succ,Nat.cast_add,Nat.cast_succ,k]
    ring
  simp_rw [e]
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (average hs hd hr) (exp_pos k).le).trans_eq ?_
  rw [mul_assoc,← exp_add,charge]
  congr 2
  unfold k
  ring

theorem pick (I : Fin n → Family) (hn : n ≤ 826376) (h : ∀ j, I j ∈ pool) :
    ∃ s ∈ usable I, cost (Fin.cons s I) ≤ cost I := by
  have k := large hn h
  have u : ∑ s ∈ usable I, cost (Fin.cons s I) ≤ ∑ _s ∈ usable I, cost I := by
    rw [sum_const,nsmul_eq_mul]
    unfold cost
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun _ hr => update I sdiff_subset k hr
  exact exists_le_of_sum_le (nonempty_dense k) u

end MIPStar.GapFormal.HalfGap.Incidence
end

/-! Choose the base sets for all translates. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {n : ℕ}

def Separated (I : Fin n → Family) :=
  ∀ i j, i ≠ j → ∀ a, (shift a (I i) ∩ I j).card ≤ 16

lemma symmetric (a : Slot) (s t : Family) :
    (shift a s ∩ t).card = (shift a t ∩ s).card := by
  rw [← shifted a (shift a s ∩ t)]
  congr 1
  ext i
  simp [mem_shift,twice,and_comm]

theorem construct (n : ℕ) (hn : n ≤ 826376) :
    ∃ I : Fin n → Family, (∀ j, I j ∈ pool) ∧ (∀ j, Clean (I j)) ∧
      Separated I ∧ cost I ≤ tests.card := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,?_⟩
    simp only [cost,charge,Finset.univ_eq_empty,sum_empty,Nat.cast_zero,zero_mul,
      sub_zero,zero_div,Real.exp_zero,sum_const,nsmul_eq_mul,mul_one,le_refl]
  | succ n ih =>
    obtain ⟨I,h,hc,z,u⟩ := ih (by omega)
    have sel := pick I (by omega) h
    simp only [legal] at sel
    obtain ⟨s,v,f⟩ := sel
    let J : Fin (n+1) → Family := Fin.cons s I
    refine ⟨J,?_,?_,?_,f.trans u⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact v.1
      | succ i => simpa only [J,Fin.cons_succ] using h i
    · intro j
      cases j using Fin.cases with
      | zero => exact v.2.1
      | succ i => simpa only [J,Fin.cons_succ] using hc i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [J,Fin.cons_zero,Fin.cons_succ,ne_eq,Fin.succ_inj]
      · exact fun k => (k trivial).elim
      · exact fun _ a => by rw [symmetric]; exact v.2.2 _ _
      · exact fun _ => v.2.2 _
      · exact z _ _

end MIPStar.GapFormal.HalfGap.Incidence
end
