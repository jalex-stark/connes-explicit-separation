import Connes.SyncScore.Strong
import Connes.ThinRepeat.Commuting

/-! A binary readout of a synchronous latent question. -/
namespace MIPStar.Connes.SyncScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {Q R Z : Type} [Fintype Q] [Fintype R] [Fintype Z]
    (S : CoStrategy Q Q R R H) (l : Z → Q) (f : Z → R → Bool)
    (hs : ∀ q u v, S.corr q q u v ≠ 0 → u=v)

noncomputable def prob (q : Q) (p : R → Bool) :=
  ∑ u, if p u then S.corr q q u u else 0

theorem off (x y : Z) (a b : Bool)
    (h : ∀ u v, S.corr (l x) (l y) u v ≠ 0 → f x u = a → f y v = b → False) :
    (ThinRepeat.cmap S l l f f).corr x y a b = 0 := by
  rw [ThinRepeat.cmap_corr]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  exact not_not.mp (fun hn => h _ _ hn (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)

include hs
theorem matched (z : Z) (a b : Bool) (h : a ≠ b) :
    (ThinRepeat.cmap S l l f f).corr z z a b = 0 := by
  apply off
  intro u v hn ha hb
  exact h (ha.symm.trans ((congrArg (f z) (hs _ _ _ hn)).trans hb))

theorem diagonal (z : Z) :
    (ThinRepeat.cmap S l l f f).corr z z true true = prob S (l z) (f z) := by
  rw [ThinRepeat.cmap_corr,prob,← Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  refine Finset.sum_eq_single u (fun v _ huv => ?_) (fun h => False.elim (h hu))
  exact not_not.mp (fun hn => huv (hs _ _ _ hn).symm)

theorem prob_total (q : Q) : ∑ u, S.corr q q u u = 1 := by
  rw [← S.corr_isProb.sum_eq_one q q]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (Finset.sum_eq_single u (fun v _ huv => not_not.mp (fun hn => huv (hs _ _ _ hn).symm))
    (by simp)).symm

#print axioms off
#print axioms matched
#print axioms diagonal
#print axioms prob_total
end MIPStar.Connes.SyncScore
