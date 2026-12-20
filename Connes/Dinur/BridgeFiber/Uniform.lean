import Connes.Dinur.BridgeFiber.Symmetry
import Mathlib.Data.Finset.Powerset

/-! Uniform sampling of any fixed number of points of a given finite support. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open Finset

/-- Uniform randomness on a finite sample space. -/
def fair (Ω : Type) [Fintype Ω] (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

theorem fair_nonneg {Ω : Type} [Fintype Ω] (o : Ω) : 0 ≤ fair Ω o := by
  unfold fair
  positivity

theorem fair_total (Ω : Type) [Fintype Ω] [Nonempty Ω] : ∑ o, fair Ω o = 1 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [fair, hn]

variable {I : Type} [DecidableEq I] {S : Finset I} {t : ℕ}

private theorem swap_mem {i k : I} (hi : i ∈ S) (hk : k ∈ S) (x : I) :
    Equiv.swap i k x ∈ S ↔ x ∈ S := by
  by_cases hxi : x = i
  · subst x
    simp [hi, hk]
  by_cases hxk : x = k
  · subst x
    simp [hi, hk]
  rw [Equiv.swap_apply_of_ne_of_ne hxi hxk]

private theorem perm_of_pairs (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (hij : i ≠ j)
    (k : I) (hk : k ∈ S) (l : I) (hl : l ∈ S) (hkl : k ≠ l) :
    ∃ e : Equiv.Perm I, e i = k ∧ e j = l ∧ ∀ x, e x ∈ S ↔ x ∈ S := by
  let u := Equiv.swap i k
  have uj : u j ∈ S := (swap_mem hi hk j).mpr hj
  have hne : k ≠ u j := by
    rw [← show u i = k from Equiv.swap_apply_left i k]
    exact u.injective.ne hij
  refine ⟨u.trans (Equiv.swap (u j) l), ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, show u i = k from Equiv.swap_apply_left i k,
        Equiv.swap_apply_of_ne_of_ne hne hkl]
  · exact Equiv.swap_apply_left (u j) l
  · intro x
    exact (swap_mem uj hl (u x)).trans (swap_mem hi hk x)

/-- Uniform t-subsets are two-transitive, including when S is a proper subset. -/
theorem powerset_twoTransitive (S : Finset I) (t : ℕ) :
    TwoTransitive (fair (S.powersetCard t)) S (fun o => o.val) := by
  intro i hi j hj hij k hk l hl hkl
  obtain ⟨e, hik, hjl, hs⟩ := perm_of_pairs i hi j hj hij k hk l hl hkl
  have equiv (B : Finset I) : B ∈ S.powersetCard t ↔ e.finsetCongr B ∈ S.powersetCard t := by
    rw [mem_powersetCard, mem_powersetCard, Equiv.finsetCongr_apply, card_map]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hb x hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      exact (hs u).mpr (hb hu)
    · intro hb x hx
      exact (hs x).mp (hb (mem_map.mpr ⟨x, hx, rfl⟩))
  refine ⟨e.finsetCongr.subtypeEquiv equiv, fun _ => rfl, ?_, ?_⟩
  · intro o
    change k ∈ o.val.map e.toEmbedding ↔ i ∈ o.val
    rw [← hik]
    exact mem_map' _
  · intro o
    change l ∈ o.val.map e.toEmbedding ↔ j ∈ o.val
    rw [← hjl]
    exact mem_map' _

/-- The normalized indicator of a uniform t-subset is a design on S. -/
theorem design_powersetCard [Fintype I] (hn : 1 < S.card) (ht : 0 < t) (hle : t ≤ S.card) :
    Design (fair (S.powersetCard t)) (uniformOn S)
      (fun o => uniformOn o.val) (coefficient S.card t) := by
  obtain ⟨U, hU⟩ := powersetCard_nonempty.mpr hle
  letI : Nonempty ↥(S.powersetCard t) := ⟨⟨U, hU⟩⟩
  refine design_of_twoTransitive ?_ (powerset_twoTransitive S t)
  exact ⟨fair_nonneg, fair_total _, hn, ht, fun o => (mem_powersetCard.mp o.property).1,
    fun o => (mem_powersetCard.mp o.property).2⟩

#print axioms design_powersetCard

end MIPStar.Connes.Dinur.BridgeFiber
