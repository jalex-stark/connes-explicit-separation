module

public import Connes.GyzInterface
public import Mathlib.Data.Finset.Max

@[expose] public section
/-!
# A weighted matching covering every smaller adjacent edge

The output uses the finite matching definition in the GYZ development.
We select one heaviest edge, assign its cost to both vertices, and
recurse on the strictly smaller set of remaining edges. No symmetry
hypothesis on the costs is needed.
-/
namespace MIPStar.Connes.OneMatch

open ThomGame.Analysis Finset
noncomputable section
variable {I : Type*} [DecidableEq I] (c : I → I → ℝ)

def Covers (M : Finset (I × I)) (e : I × I) : Prop :=
  ∃ f ∈ M, c e.1 e.2 ≤ c f.1 f.2 ∧
    (e.1 ∈ finitePairEndpoints f ∨ e.2 ∈ finitePairEndpoints f)

theorem greedy_aux (S : Finset (I × I))
    (hc : ∀ e ∈ S, 0 < c e.1 e.2 ∧ e.1 ≠ e.2) :
    ∃ M : Finset (I × I), M ⊆ S ∧
      IsFinitePairMatching (fun i j => 0 < c i j) M ∧ (∀ e ∈ S, Covers c M e) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨e,he,hmax⟩ := S.exists_max_image (fun t => c t.1 t.2) h
      let T := S.filter fun f => Disjoint (finitePairEndpoints e) (finitePairEndpoints f)
      have hf : T ⊆ S := filter_subset _ _
      have lt : T ⊂ S := by
        refine ⟨hf,fun hs => ?_⟩
        have hdis := (mem_filter.mp (hs he)).2
        exact (disjoint_left.mp hdis) (a:=e.1) (by simp) (by simp)
      obtain ⟨M,hM,hm,hd⟩ := ih T lt (fun f h => hc f (hf h))
      have cut (f) (h : f ∈ M) := (mem_filter.mp (hM h)).2
      refine ⟨insert e M,insert_subset he (hM.trans hf),⟨?_,?_⟩,?_⟩
      · intro f h
        rcases mem_insert.mp h with rfl|h
        · exact hc _ he
        exact hm.1 _ h
      · intro f h g k hfg
        rcases mem_insert.mp h with rfl|hf₁
        · rcases mem_insert.mp k with rfl|k
          · exact (hfg rfl).elim
          exact cut _ k
        rcases mem_insert.mp k with rfl|k
        · exact (cut _ hf₁).symm
        exact hm.2 hf₁ k hfg
      intro f h
      by_cases hdis : Disjoint (finitePairEndpoints e) (finitePairEndpoints f)
      · obtain ⟨g,hg,hc,ht⟩ := hd f (mem_filter.mpr ⟨h,hdis⟩)
        exact ⟨g,mem_insert_of_mem hg,hc,ht⟩
      refine ⟨e,mem_insert_self _ _,hmax f h,?_⟩
      obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hdis
      rcases (mem_finitePairEndpoints _ _).mp hj with rfl|rfl
      · exact Or.inl hi
      exact Or.inr hi
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅,by simp [IsFinitePairMatching]⟩

theorem greedy [Fintype I] (h : ∀ i, c i i ≤ 0) :
    ∃ M : Finset (I × I), IsFinitePairMatching (fun i j => 0 < c i j) M ∧
      ∀ i j, 0 < c i j → Covers c M (i,j) := by
  classical
  let S := univ.filter fun e : I × I => 0 < c e.1 e.2
  have hS : ∀ e ∈ S, 0 < c e.1 e.2 ∧ e.1 ≠ e.2 := by
    intro e he
    have ht := (mem_filter.mp he).2
    exact ⟨ht,fun heq => (not_lt_of_ge (h e.2)) (heq ▸ ht)⟩
  obtain ⟨M,_,hm,hc⟩ := greedy_aux c S hS
  exact ⟨M,hm,fun i j hij => hc (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩)⟩

end
end MIPStar.Connes.OneMatch
