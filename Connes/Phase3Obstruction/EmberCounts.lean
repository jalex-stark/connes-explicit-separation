import Connes.Phase3Obstruction.EmberTable

/-! Decode the six fee totals. The extra digit bounds each of the
six counts and rules out carries. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open RootSOS RootSOS.Witness Finset
set_option maxHeartbeats 300000
set_option maxRecDepth 16000

def index (n : ℕ) : Fin 6 := ⟨n%6, Nat.mod_lt _ (by decide)⟩
def uses (i : Fin 6) : Word → ℕ
  | [] => 0
  | k :: w => (if index k = i then 1 else 0) + uses i w

theorem digits (w : Word) : tag w = ∑ i : Fin 6, mark i.val * uses i w := by
  induction w with
  | nil => simp [tag,uses]
  | cons k w ih =>
    simp only [tag,uses,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,
      if_true,← ih]
    simp [mark,index]

def weight (i : Fin 6) := ∑ j : Idx, ∑ k : Idx, Ray.charge j k * uses i (names j k)

theorem together :
    (∑ i : Fin 6, mark i.val * weight i) = 366966036352064289999216057781944952055900394592072615167496062750152872053628377224 := by
  rw [← packed]
  simp only [weight,charge,digits,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem uniq {a b c d : ℕ} (ha : a < 1000000000000) (hc : c < 1000000000000)
    (h : a + 1000000000000*b = c + 1000000000000*d) : a = c ∧ b = d := by
  have e := congrArg (fun x => x % 1000000000000) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at e
  subst c
  exact ⟨rfl,mul_left_cancel₀ (by decide) (Nat.add_left_cancel h)⟩

private theorem unpack (a0 a1 a2 a3 a4 a5 : ℕ)
    (h : mark 0*a0 + (mark 1*a1 + (mark 2*a2 + (mark 3*a3 + (mark 4*a4 + (mark 5*a5))))) = 366966036352064289999216057781944952055900394592072615167496062750152872053628377224) :
    a0 = 53628377224 ∧ a1 = 62750152872 ∧ a2 = 72615167496 ∧ a3 = 55900394592 ∧ a4 = 57781944952 ∧ a5 = 64289999216 := by
  norm_num [mark,radix] at h
  have b : a0 < 1000000000000 ∧ a1 < 1000000000000 ∧ a2 < 1000000000000 ∧
      a3 < 1000000000000 ∧ a4 < 1000000000000 ∧ a5 < 1000000000000 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [h,Nat.zero_le a0,Nat.zero_le a1,Nat.zero_le a2,Nat.zero_le a3,Nat.zero_le a4,Nat.zero_le a5]
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := b
  have z0 : (a0 + 1000000000000*((a1 + 1000000000000*((a2 + 1000000000000*((a3 + 1000000000000*((a4 + 1000000000000*((a5 + 1000000000000*(a0 + (a1 + (a2 + (a3 + (a4 + (a5))))))))))))))))) = 366966036352064289999216057781944952055900394592072615167496062750152872053628377224 := by linarith only [h]
  have ⟨v0,z1⟩ := uniq (a:=a0) (c:=53628377224)
    (b:=(a1 + 1000000000000*((a2 + 1000000000000*((a3 + 1000000000000*((a4 + 1000000000000*((a5 + 1000000000000*(a0 + (a1 + (a2 + (a3 + (a4 + (a5)))))))))))))))) (d:=366966036352064289999216057781944952055900394592072615167496062750152872) b0 (by decide) z0
  have ⟨v1,z2⟩ := uniq (a:=a1) (c:=62750152872)
    (b:=(a2 + 1000000000000*((a3 + 1000000000000*((a4 + 1000000000000*((a5 + 1000000000000*(a0 + (a1 + (a2 + (a3 + (a4 + (a5)))))))))))))) (d:=366966036352064289999216057781944952055900394592072615167496) b1 (by decide) z1
  have ⟨v2,z3⟩ := uniq (a:=a2) (c:=72615167496)
    (b:=(a3 + 1000000000000*((a4 + 1000000000000*((a5 + 1000000000000*(a0 + (a1 + (a2 + (a3 + (a4 + (a5)))))))))))) (d:=366966036352064289999216057781944952055900394592) b2 (by decide) z2
  have ⟨v3,z4⟩ := uniq (a:=a3) (c:=55900394592)
    (b:=(a4 + 1000000000000*((a5 + 1000000000000*(a0 + (a1 + (a2 + (a3 + (a4 + (a5)))))))))) (d:=366966036352064289999216057781944952) b3 (by decide) z3
  have ⟨v4,z5⟩ := uniq (a:=a4) (c:=57781944952)
    (b:=(a5 + 1000000000000*(a0 + (a1 + (a2 + (a3 + (a4 + (a5)))))))) (d:=366966036352064289999216) b4 (by decide) z4
  have ⟨v5,_⟩ := uniq (a:=a5) (c:=64289999216)
    (b:=a0 + (a1 + (a2 + (a3 + (a4 + (a5)))))) (d:=366966036352) b5 (by decide) z5
  exact ⟨v0,v1,v2,v3,v4,v5⟩

theorem countsFor (weight : Fin 6 → ℕ)
    (h : (∑ i : Fin 6, mark i.val * weight i) =
      366966036352064289999216057781944952055900394592072615167496062750152872053628377224) :
    weight 0 = 53628377224 ∧ weight 1 = 62750152872 ∧ weight 2 = 72615167496 ∧ weight 3 = 55900394592 ∧ weight 4 = 57781944952 ∧ weight 5 = 64289999216 := by
  have e (f : Fin 6 → ℕ) : ∑ i, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [e] at h
  exact unpack (weight 0) (weight 1) (weight 2) (weight 3) (weight 4) (weight 5) h

theorem counts :
    weight 0 = 53628377224 ∧ weight 1 = 62750152872 ∧ weight 2 = 72615167496 ∧ weight 3 = 55900394592 ∧ weight 4 = 57781944952 ∧ weight 5 = 64289999216 := by
  exact countsFor weight together

#print axioms counts
end MIPStar.Connes.Phase3Obstruction.Ember
