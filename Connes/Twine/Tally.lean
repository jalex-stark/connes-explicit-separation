import Connes.ClipChunks
import Connes.Twine.Pins
import Connes.Cross.Sound

/-! Count exact wins without reducing a quadratic search through all
rules inside the kernel. First verify that each recorded pair is unique. -/
namespace MIPStar.Connes.Twine.Tally

open Square Trit Clip

variable {l w : ℕ}

def counts (r : Check l w) : ℕ :=
  ((List.finRange 3).map fun i => ((List.finRange 2).filter (r.accept i)).length).sum

def separate (s : Scheme l w) : Bool :=
  (List.finRange l).all fun i => decide (((line i (s i)).map Rule.asks).Nodup)

theorem row (i : Fin l) (r : Request w) (p : Fin l × Fin w)
    (h : p ∈ (line i r).map Rule.asks) : p.1 = i := by
  obtain ⟨q,eq,rfl⟩ := List.mem_map.mp h
  rcases List.mem_cons.mp eq with rfl|m
  · rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem unique {s : Scheme l w} (h : separate s = true) :
    ((rules s).map Rule.asks).Nodup := by
  rw [rules,List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun i e => of_decide_eq_true (List.all_eq_true.mp h i e),?_⟩
  apply (List.nodup_finRange l).imp
  intro a b e p u v
  exact e ((row a _ p u).symm.trans (row b _ p v))

theorem tally_at {s : Scheme l w} (h : ((rules s).map Rule.asks).Nodup)
    {r : Check l w} (e : r ∈ rules s) (i : J) :
    (Clip.spec s).test r.x r.y i = r.accept i := by
  funext j
  apply Bool.eq_iff_iff.mpr
  change (rules s).all _ = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro k
    simpa using k r e
  · intro y u a
    split
    next v =>
      have t : u = r := List.inj_on_of_nodup_map h a e (Prod.ext v.1 v.2)
      rwa [t]
    next => rfl

theorem tally {s : Scheme l w} (h : separate s = true)
    (v : (rules s).all Rule.relevant = true) :
    (Clip.game s).weights.length = (rules s).length ∧
    (Clip.game s).wins.length = ((rules s).map counts).sum := by
  have r := unique h
  have t : (Clip.spec s).pairs = (rules s).map Rule.asks := by
    change (((rules s).filter Rule.relevant).map Rule.asks).dedup = _
    rw [List.filter_eq_self.mpr (List.all_eq_true.mp v),List.dedup_eq_self.mpr r]
  refine ⟨((Clip.spec s).mass.trans (congrArg List.length t)).trans (List.length_map _),?_⟩
  change ((Clip.spec s).pairs.flatMap (Clip.spec s).wins).length = _
  rw [t,List.length_flatMap,List.map_map]
  congr 1
  apply List.map_congr_left
  intro u e
  simp only [Function.comp_apply,FiniteSpec.wins,Rule.asks,List.length_flatMap,
    List.length_map,tally_at r e,counts]

end MIPStar.Connes.Twine.Tally
