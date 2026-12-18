module

public import Connes.OneMatch.Greedy

@[expose] public section
/-! Each edge in an undirected matching supplies two disjoint directed tests. -/
namespace MIPStar.Connes.CapPrice
open ThomGame.Analysis Finset

variable {I : Type} [DecidableEq I] {R : I → I → Prop} {M : Finset (I × I)}

def src (M : Finset (I × I)) : M ⊕ M → I := Sum.elim (fun e => e.val.1) (fun e => e.val.2)
def dst (M : Finset (I × I)) : M ⊕ M → I := Sum.elim (fun e => e.val.2) (fun e => e.val.1)

theorem cross (hm : IsFinitePairMatching R M) (e f : M) : e.val.1 ≠ f.val.2 := by
  intro h
  by_cases he : e = f
  · subst f
    exact (hm.1 e.val e.property).2 h
  have hd := hm.2 e.property f.property (fun h => he (Subtype.ext h))
  exact (Finset.disjoint_left.mp hd) (a := e.val.1) (by simp) (by simp [h])

theorem src_inj (hm : IsFinitePairMatching R M) : Function.Injective (src M) := by
  rintro (e|e) (f|f) h
  · exact congrArg Sum.inl (finitePairMatching_fst_injective hm h)
  · exact (cross hm e f h).elim
  · exact (cross hm f e h.symm).elim
  exact congrArg Sum.inr (finitePairMatching_snd_injective hm h)

theorem dst_inj (hm : IsFinitePairMatching R M) : Function.Injective (dst M) := by
  rintro (e|e) (f|f) h
  · exact congrArg Sum.inl (finitePairMatching_snd_injective hm h)
  · exact (cross hm f e h.symm).elim
  · exact (cross hm e f h).elim
  exact congrArg Sum.inr (finitePairMatching_fst_injective hm h)

end MIPStar.Connes.CapPrice
