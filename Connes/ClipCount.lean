import Connes.ClipQuery

/-! CLIP §5. Unit support, exact rule counts and exact answer counts
for a scheme with distinct comparisons at each question. -/
namespace MIPStar.Connes.Clip

open Square Trit
variable {l w : ℕ} {s : Scheme l w}

def addresses (z : Request w) := z.key.1 :: z.tests.map Prod.fst

def distinct (s : Scheme l w) :=
  (List.finRange l).all fun i => decide (addresses (s i)).Nodup

theorem line_map (i : Fin l) (d : Request w) :
    (line i d).map Rule.asks = (addresses d).map (Prod.mk i) := by
  simp [line,addresses,List.map_map,Function.comp_def,Rule.asks]

theorem nodup (h : distinct s = true) : ((rules s).map Rule.asks).Nodup := by
  rw [rules,List.map_flatMap]
  simp only [line_map]
  apply List.nodup_flatMap.mpr
  constructor
  · intro i u
    have e : (addresses (s i)).Nodup := of_decide_eq_true (List.all_eq_true.mp h _ u)
    exact e.map (fun _ _ v => (Prod.mk.inj v).2)
  · refine (List.nodup_finRange l).imp ?_
    intro i j e t a b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,z⟩ := List.mem_map.mp b
    exact e (Prod.mk.inj z).1.symm

theorem relevant {r : Check l w} (h : r ∈ rules s) : Rule.relevant r = true := by
  obtain ⟨i,_,t⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp t with rfl | t
  · apply Rule.relevant_of_bad (i := 2) (j := (s i).key.2)
    simp [primary]
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp t
    apply Rule.relevant_of_bad (i := 1) (j := a.2)
    simp [secondary]

theorem pairs_eq (h : distinct s = true) : (spec s).pairs = (rules s).map Rule.asks := by
  unfold spec Rule.spec
  dsimp only
  rw [List.filter_eq_self.mpr (fun _ a => relevant a)]
  exact List.dedup_eq_self.mpr (nodup h)

theorem weight_count (h : distinct s = true) : (game s).weights.length = (rules s).length := by
  rw [game,FiniteSpec.mass,pairs_eq h,List.length_map]

theorem single (h : distinct s = true) {r : Check l w} (hr : r ∈ rules s) :
    (spec s).test r.x r.y = r.accept := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun i => ?_,fun i => ?_⟩
  · have v := List.all_eq_true.mp i r hr
    simpa using v
  · apply List.all_eq_true.mpr
    intro t ht
    dsimp only
    split
    next z =>
      have eq := List.inj_on_of_nodup_map (nodup h) ht hr (Prod.ext z.1 z.2)
      rwa [eq]
    · rfl

#print axioms weight_count
#print axioms single

end MIPStar.Connes.Clip
