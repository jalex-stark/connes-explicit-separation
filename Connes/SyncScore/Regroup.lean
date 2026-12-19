import Connes.SyncScore.Latent

/-! Different events may be answered by different latent questions if the winning events partition the state. -/
namespace MIPStar.Connes.SyncScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open EventScore (Left Right)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

variable (G : Game X Y A B) (e : Bool ≃ B)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {Q R : Type} [Fintype Q] [Fintype R]

theorem read_events (S : CoStrategy Q Q R R H) (q : Q) (l : X → A → Q) (r : Y → Q)
    (f : X → A → R → Bool) (g : Y → R → B)
    (hs : ∀ q u v, S.corr q q u v ≠ 0 → u=v)
    (hd : ∀ x y i u v, S.corr (l x i) (r y) u v ≠ 0 → f x i u = true → G.V x y i (g y v) = true)
    (hc : ∀ x i j u v, S.corr (l x i) (l x j) u v ≠ 0 → f x i u = true → f x j v = true → i=j)
    (hz : ∀ x, ∑ i, prob S (l x i) (f x i) = 1) : Strong G e := by
  let b : Right X Y A → Q := Sum.elim r (Option.elim · q fun z => l z.1 z.2)
  let t : Right X Y A → R → Bool := Sum.elim (fun y v => e.symm (g y v))
    (Option.elim · (fun _ => false) fun z => f z.1 z.2)
  refine ⟨H,_,_,_,ThinRepeat.cmap S b b t t,matched S b t hs,?_,?_,?_⟩
  · intro x y i a hv
    apply off
    intro u v hn hu hv'
    have he : g y v = a := e.symm.injective hv'
    rw [← he,hd x y i u v hn hu] at hv
    contradiction
  · intro x i j e
    apply off
    intro u v hn hu hv
    exact e (hc x i j u v hn hu hv)
  · intro x
    simp only [diagonal S b t hs]
    exact hz x

theorem regroup (S : CoStrategy Q Q R R H) (q : Q)
    (l : X → Q) (r : Y → Q) (f : X → R → A) (g : Y → R → B)
    (hs : ∀ q u v, S.corr q q u v ≠ 0 → u=v)
    (hg : ∀ x y u v, S.corr (l x) (r y) u v ≠ 0 → G.V x y (f x u) (g y v) = true) :
    Strong G e := by
  apply read_events G e S q (fun x _ => l x) r (fun x a u => decide (f x u = a)) g hs
  · intro x y i u v h hp
    rw [← of_decide_eq_true hp]
    exact hg _ _ _ _ h
  · intro x i j u v h hi hj
    rw [← of_decide_eq_true hi,← of_decide_eq_true hj,hs _ _ _ h]
  · intro x
    unfold prob
    rw [Finset.sum_comm]
    simp only [decide_eq_true_eq,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact prob_total S hs _

#print axioms read_events
#print axioms regroup
end MIPStar.Connes.SyncScore
