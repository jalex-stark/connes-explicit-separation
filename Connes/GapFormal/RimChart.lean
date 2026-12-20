import Connes.GapFormal.RimSequence

/-! costpacked.tex. Incidence choice with the advertised occupancy and overlap. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- The coordinates used in one slot of the third row (sec:packed). -/
def active (I : Index → Places) (t : Label) : Finset Index := univ.filter (fun j => t ∈ I j)

/-- All combinatorial conditions imposed on the choice of incidence sets (sec:packed). -/
structure Chart where
  slots : Index → Places
  card : ∀ j, (slots j).card = 54
  overlap : Separated slots
  bound : ∀ t, (active slots t).card ≤ 87765811

/-- The potential bound implies the integer occupancy cap of 87,765,811 (sec:packed). -/
private lemma bound {a : ℕ}
    (h : energy ((a:ℝ)-476237004*p) ≤ 476237004*296) : a ≤ 87765811 := by
  by_contra! hn
  have g : (87765812:ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt hn
  have k : (87765812:ℝ)-476237004*p ≤ max ((a:ℝ)-476237004*p) 0 :=
    (sub_le_sub_right g _).trans (le_max_left _ _)
  have v := (pow_le_pow_left₀ (by norm_num [p]) k 2).trans h
  norm_num [p] at v

/-- Existence requires no hypothesis on the field (sec:packed). -/
theorem available : Nonempty Chart := by
  obtain ⟨I,m,s,l⟩ := construct 476237004 le_rfl
  refine ⟨I,fun j => (mem_pool _).mp (m j),s,fun i => bound ?_⟩
  have x := (single_le_sum (f:=fun i => energy (load I i)) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans l
  simp only [load,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at x
  exact x

namespace Chart
variable (C : Chart)

/-- Enumerate the 54 chosen labels of an index (sec:packed). -/
def order (j : Index) : Diag ≃ ↥(C.slots j) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,C.card])).symm

/-- Label assigned to a given diagonal position (sec:packed). -/
def slot (j : Index) (i : Diag) : Label := C.order j i

/-- The chosen label activates its original index (sec:packed). -/
lemma belongs (j : Index) (i : Diag) : j ∈ active C.slots (C.slot j i) :=
  mem_filter.mpr ⟨mem_univ _,(C.order j i).property⟩

/-- Sum over the diagonal by summing over the chosen label set (sec:packed). -/
lemma visit (j : Index) (f : Label → ℝ) :
    ∑ i, f (C.slot j i) = ∑ t ∈ C.slots j, f t := by
  rw [← sum_coe_sort (C.slots j) f]
  exact (C.order j).sum_comp (fun t => f t.val)

end Chart
#print axioms available
#print axioms Chart.visit
end MIPStar.GapFormal.ScalePrice.Incidence
