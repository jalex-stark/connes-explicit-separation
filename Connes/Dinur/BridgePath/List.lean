import Connes.Dinur.BridgePath.Dual
import Connes.Dinur.BridgePath.Tail

/-! Finite union bound for the existence of a regular good mask source. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

variable {U : Type} [Fintype U] [AddCommGroup U]

/-- The binomial condition in §4 suffices. Count all two-column maps
independently, then extend each deficient column span to a plane. This
retains every previously detected character and can only add detections. -/
theorem exists_mask_list (H : Twist U) (hsym : ∀ u w, H.bit u w = H.bit w u)
    (hinj : Function.Injective H.bit) (size : 3 ≤ Fintype.card U) {K d : ℕ}
    (tail : (Fintype.card U - 1) * (∑ i ∈ range d, K.choose i * 3^i) < 4^K) :
    ∃ D : Source (Fin K) U, D.Regular ∧ D.Good d := by
  classical
  let Z := (univ : Finset U).erase 0
  let bad (z : U) := Tail.bad (Tail.detect (H.bit z)) K d
  let M := Fintype.card (U × U) ^ K
  let L := ∑ i ∈ range d, K.choose i * 3^i
  have hZ : Z.card = Fintype.card U - 1 := by
    rw [show Z = _ from rfl, Finset.card_erase_of_mem (mem_univ _), card_univ]
  have hcount : 4^K * (Z.biUnion bad).card ≤ M * ((Fintype.card U - 1) * L) := by
    refine (Nat.mul_le_mul_left (4^K) Finset.card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _z ∈ Z, M * L := by
        refine sum_le_sum fun z hz => ?_
        have hn : z ≠ 0 := (Finset.mem_erase.mp hz).1
        exact Tail.count (Tail.quarter (H.right z) (H.detects hinj hn)) K d
      _ = _ := by rw [sum_const, smul_eq_mul, hZ]; ring
  have hM : 0 < M := pow_pos Fintype.card_pos _
  have hsmall : (Z.biUnion bad).card < (univ : Finset (Fin K → U × U)).card := by
    rw [card_univ, Fintype.card_pi_const]
    apply Nat.lt_of_mul_lt_mul_left (a := 4^K)
    exact hcount.trans_lt ((Nat.mul_lt_mul_of_pos_left tail hM).trans_eq (mul_comm _ _))
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  let D : Source (Fin K) U := ⟨fun j => (v j).1, fun j => (v j).2⟩
  apply D.regularize size
  intro f hf hn
  obtain ⟨z,rfl⟩ := H.complete hsym hinj hf
  have hnz : z ≠ 0 := by
    intro hz
    obtain ⟨u,hu⟩ := hn
    rw [hz,H.zero_left] at hu
    contradiction
  by_contra! hbad
  apply hv
  exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨hnz,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩

/-- From the same binomial condition obtain all the exact sampling data
needed by the normalized path theorem. -/
theorem exists_charts (H : Twist U) (hsym : ∀ u w, H.bit u w = H.bit w u)
    (hinj : Function.Injective H.bit) (size : 3 ≤ Fintype.card U) {K d : ℕ}
    (tail : (Fintype.card U - 1) * (∑ i ∈ range d, K.choose i * 3^i) < 4^K) :
    ∃ D : Source (Fin K) U, D.Regular ∧ D.Good d ∧ Nonempty (Charts D H) := by
  obtain ⟨D,reg,good⟩ := exists_mask_list H hsym hinj size tail
  exact ⟨D,reg,good,⟨Charts.ofRegular hinj reg⟩⟩

#print axioms exists_mask_list
#print axioms exists_charts
end MIPStar.Connes.Dinur.BridgePath
