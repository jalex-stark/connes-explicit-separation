import Connes.PinScore.Events

/-! The source verifier forces both key branches and the two opposite tag branches. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open EventScore (Right corr_dot corr_l corr_r)
open BinaryScore (bits dprod dprod_swap)
open SyncScore (event Model agree symmetry)

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Right (Fin l) (Fin w) J) (Right (Fin l) (Fin w) J) Bool Bool H)
    (hs : ∀ z a b, a ≠ b → S.corr z z a b = 0)

variable (s : Scheme l w)
    (hd : ∀ x y i b, (spec s).played.w x y ≠ 0 → (spec s).played.V x y i b = false →
      S.corr (event x i) (.inl y) true ((bits rfl).symm b) = 0)

include hd

theorem forbidden {r : Check l w} (hr : r ∈ rules s) {a : J} {b : K}
    (bad : r.accept a b = false) :
    S.corr (event r.x a) (.inl r.y) true ((bits rfl).symm b) = 0 := by
  have h := Rule.fails (Equiv.refl _) (Equiv.refl _) (rules s) hr bad
  apply hd _ _ _ _ (((spec s).present _ _).mpr h.1).ne'
  rw [Bool.eq_false_iff]
  intro hc
  have ht := (((spec s).win r.x r.y a b).mp hc).2
  exact Bool.false_ne_true (h.2.symm.trans ht)

theorem exclude {r : Check l w} (hr : r ∈ rules s) {a : J} {b : K}
    (bad : r.accept a b = false) :
    dprod (branch S r.x a) (pin S (r.y,b)) = 0 := by
  rw [← forbidden S s hd hr bad, corr_dot]
  rfl

include hs

theorem force {r : Check l w} (hr : r ∈ rules s) {a : J} {b : K}
    (bad : r.accept a (opp b) = false) :
    dprod (branch S r.x a) (pin S (r.y,b)) = prob S r.x a := by
  have h := ((bits rfl).symm.sum_comp (S.corr (event r.x a) (.inl r.y) true)).trans
    (corr_l S _ _ true)
  rw [Fin.sum_univ_two] at h
  have e := forbidden S s hd hr bad
  rw [← sum_prob S hs]
  unfold branch pin
  dsimp only
  rw [← corr_dot,← h]
  fin_cases b <;> simp [opp] at e ⊢ <;> rw [e]

#print axioms forbidden
#print axioms exclude
#print axioms force
end MIPStar.Connes.PinScore
