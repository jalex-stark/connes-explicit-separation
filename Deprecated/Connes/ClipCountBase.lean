import Connes.ClipQuery

/-! CLIP §5. Unit support, exact rule counts and exact answer counts
for a scheme with distinct comparisons at each question. -/
namespace MIPStar.Connes.Clip

open Square Trit
variable {l w : ℕ} {s : Scheme l w}

def addresses (z : Request w) := z.key.1 :: z.tests.map Prod.fst

theorem line_map (i : Fin l) (d : Request w) :
    (line i d).map Rule.asks = (addresses d).map (Prod.mk i) := by
  simp [line,addresses,List.map_map,Function.comp_def,Rule.asks]

theorem relevant {r : Check l w} (h : r ∈ rules s) : Rule.relevant r = true := by
  obtain ⟨i,_,t⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp t with rfl | t
  · apply Rule.relevant_of_bad (i := 2) (j := (s i).key.2)
    simp [primary]
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp t
    apply Rule.relevant_of_bad (i := 1) (j := a.2)
    simp [secondary]

end MIPStar.Connes.Clip
