import Connes.Phase3Wing.IrisData
import Connes.Pack.Count

/-! Count the supported pairs and their accepting entries locally,
combining only the two trits with the same primary question. -/
namespace MIPStar.Connes.Phase3Wing.Iris
open Square Pack
variable {d w : ℕ} (s : Layout d w)

private def branchRules (x : Fin d) (i : K) := Clip.line (pos x i) (s (pos x i))

private def atRow (x : Fin d) := ((branchRules s x 0 ++ branchRules s x 1).map liftRule)

private theorem local_member (x : Fin d) (r : PairTest d w) :
    r ∈ atRow s x ↔ r ∈ pairs s ∧ r.x = x := by
  unfold atRow branchRules pairs Clip.rules
  have primary {i : Fin (d*2)} {t : Clip.Check (d*2) w}
      (e : t ∈ Clip.line i (s i)) : t.x = i := by
    simp only [Clip.line,List.mem_cons,List.mem_map] at e
    rcases e with rfl|⟨_,_,rfl⟩ <;> rfl
  constructor
  · intro e
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp e
    rcases List.mem_append.mp h with k | k
    · exact ⟨List.mem_map.mpr ⟨t,List.mem_flatMap.mpr ⟨_,by simp,k⟩,rfl⟩,
        (congrArg place (primary k)).trans (place_pos _ _)⟩
    · exact ⟨List.mem_map.mpr ⟨t,List.mem_flatMap.mpr ⟨_,by simp,k⟩,rfl⟩,
        (congrArg place (primary k)).trans (place_pos _ _)⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp ht
    apply List.mem_map.mpr
    refine ⟨t,List.mem_append.mpr ?_,rfl⟩
    rw [show (liftRule t).x = place i from congrArg place (primary e)]
    have k : t ∈ Clip.line (pos (place i) (branch i)) (s (pos (place i) (branch i))) := by
      rw [pos_place]
      exact e
    rcases yes_no (branch i) with a|a
    · exact .inl (a ▸ k)
    · exact .inr (a ▸ k)

private def trimmed (p : Fin d × Fin w) :=
  (Rule.spec (Equiv.refl _) (Equiv.refl _) (atRow s p.1)).wins p

private theorem local_test (p : Fin d × Fin w) : (sheet s).wins p = trimmed s p := by
  have eq : (sheet s).test p.1 p.2 =
      (Rule.spec (Equiv.refl _) (Equiv.refl _) (atRow s p.1)).test p.1 p.2 := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [sheet,Rule.spec,List.all_eq_true,local_member]
    constructor
    · exact fun k r e => k r e.1
    · intro k r e
      by_cases h : r.x = p.1
      · exact k r ⟨e,h⟩
      · simp only [h,false_and,if_false]
  simp only [trimmed,FiniteSpec.wins,eq]
  rfl

private theorem count_wins : (rect s).wins.length =
    ((edges (row s)).flatMap (trimmed s)).length := by
  have g : (edges (row s)).Nodup := edges_distinct (fun _ => List.nodup_dedup _)
  have h : (sheet s).pairs.Perm (edges (row s)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) g).mpr
    rintro ⟨x,y⟩
    exact (sheet_mem s x y).trans (edges_mem _ _ _).symm
  change ((sheet s).pairs.flatMap (sheet s).wins).length = _
  rw [show (sheet s).wins = trimmed s from funext (local_test s)]
  exact (h.flatMap_right (trimmed s)).length_eq

set_option maxRecDepth 65536
set_option maxHeartbeats 4600000

theorem rect_mass : (sheet scheme).pairs.length = 184 :=
  (sheet_length _).trans (by decide)

theorem exact_size : smaller.weights.length = 184 ∧ smaller.wins.length = 948 :=
  ⟨(sheet scheme).mass.trans rect_mass,(count_wins _).trans (by decide)⟩

theorem unit_weights : ∀ v ∈ smaller.weights, v.2.2 = 1 := by
  intro v h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  rfl

#print axioms rect_mass
#print axioms exact_size
#print axioms unit_weights
end MIPStar.Connes.Phase3Wing.Iris
