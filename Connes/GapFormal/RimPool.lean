import Connes.GapFormal.RimNumber

/-! costincidence.tex. A dense pool of choices at every stage. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {n : ℕ}

/-- Candidates avoiding excessive overlap with all earlier choices (sec:incidence). -/
def usable (I : Fin n → Places) := pool \ univ.biUnion (fun j => heavy (I j))

/-- Each usable candidate meets every previous set in at most 29 positions (sec:incidence). -/
lemma legal {I : Fin n → Places} {s : Places} :
    s ∈ usable I ↔ s ∈ pool ∧ ∀ j, (I j ∩ s).card ≤ 29 := by
  simp only [usable,mem_sdiff,mem_biUnion,mem_univ,true_and,heavy,mem_filter]
  constructor
  · exact fun h => ⟨h.1,fun i => le_of_not_gt fun k => h.2 ⟨i,h.1,k⟩⟩
  · exact fun h => ⟨h.1,fun ⟨i,_,k⟩ => (h.2 i).not_gt k⟩

/-- Remove at most one part in 200 from the pool (sec:incidence). -/
private lemma size' {a b c d : ℕ} (h : 200*b ≤ a) (k : c+d=a) (w : d ≤ b) :
    199*a ≤ 200*c := by omega

/-- Convert the full incidence count into a bound relative to the surviving pool (sec:incidence). -/
private lemma mass' {a b c d : ℕ} (h : c ≤ b) (k : 296*b = 54*a) (w : 199*a ≤ 200*d) :
    199*296*c ≤ 200*54*d := by omega

/-- At least 199 out of every 200 candidates remain available (sec:incidence). -/
lemma size {I : Fin n → Places} (hn : n ≤ 476237004) (h : ∀ j, I j ∈ pool) :
    199*pool.card ≤ 200*(usable I).card := by
  have p : 200*(univ.biUnion (fun j => heavy (I j))).card ≤ pool.card := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 476237004)
    rw [← mul_assoc,mul_sum]
    refine le_trans (b:=∑ _i : Fin n, pool.card) (sum_le_sum fun i _ => ?_) ?_
    · rw [Nat.mul_comm 476237004]
      exact excluded (h i)
    · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hn
  have k := card_sdiff_add_card_inter pool (univ.biUnion fun j => heavy (I j))
  have w := card_le_card (inter_subset_right (s₁:=pool)
    (s₂:=univ.biUnion fun j => heavy (I j)))
  exact size' p k w

/-- Upper bound on the conditional inclusion probability in any usable pool (sec:incidence). -/
def p : ℝ := (200*54)/(199*296)

/-- Bound the excess inclusion count of each label in a dense subpool (sec:incidence). -/
lemma mass (S : Finset Places) (h : S ⊆ pool) (d : 199*pool.card ≤ 200*S.card)
    (i : Label) : (∑ t ∈ S, ((if i ∈ t then 1 else 0:ℝ)-p)) ≤ 0 := by
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have hi := card_le_card (filter_subset_filter (fun t => i ∈ t) h)
  have k := marginal i
  have r : 199*296*(S.filter (fun t => i ∈ t)).card ≤ 200*54*S.card := mass' hi k d
  have y : 199*296*((S.filter (fun t => i ∈ t)).card:ℝ) ≤ 200*54*S.card := by exact_mod_cast r
  unfold p
  linarith only [y]

#print axioms size
#print axioms mass
end MIPStar.GapFormal.ScalePrice.Incidence
