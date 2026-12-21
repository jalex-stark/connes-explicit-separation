import Connes.GapFormal.Frozen
import Connes.GapFormal.ActiveCounts

/-! Dinur/paper/costrest.tex eq:inspect. A swap of the uninspected positions
realizes exactly the fresh law m/U. This does not condition on the
answers or provide the players with an inspection flag. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Finset Function
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B : Type}

/-- Exchange the uninspected coordinates of two samples (eq:inspect). -/
def swapFree (T : Finset (Fin n)) (p : Sample n X Y × Sample n X Y) :=
  (fixAt T p.1 p.2,fixAt T p.2 p.1)

/-- Swapping the uninspected coordinates twice restores both strings (eq:inspect). -/
lemma swap_inv (T : Finset (Fin n)) : Involutive (swapFree (X := X) (Y := Y) T) := by
  rintro ⟨z,y⟩
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ T <;> simp [swapFree,fixAt,h]

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {G : Game X Y A B} {a : Active X Y} {q : ℝ}

/-- A conditional game for the uninspected slots. The predicate of H plays no role in the
distributional identity or in UnitCost (eq:inspect). -/
structure SkipLaw (G H : Game X Y A B) (a : Active X Y) (q : ℝ) (U : ℝ) : Prop where
  total : H.total ≠ 0
  eq : ∀ x y, H.μ x y = G.μ x y * Coin.skip q (a.prob x y) / U

/-- Inspection-mask probability conditional on the visible question string (eq:inspect). -/
def maskProb (a : Active X Y) (q : ℝ) (b : Mask n) (z : Sample n X Y) :=
  Coin.mass (Coin.inspect (a.word z) q) b

variable {H : Game X Y A B} {U : ℝ}
namespace SkipLaw
variable (h : SkipLaw G H a q U) (b : Mask n)
include h

omit [Fintype A] [Fintype B] in
/-- Swapping the uninspected coordinates preserves the weighted pair of sample laws (eq:inspect). -/
private lemma preserve (p : Sample n X Y × Sample n X Y) :
    let v := swapFree (Coin.inspected b) p
    prob (copies n G) v.1 * maskProb a q b v.1 * prob (copies n H) v.2 =
      prob (copies n G) p.1 * maskProb a q b p.1 * prob (copies n H) p.2 := by
  simp only [prob,maskProb,Coin.mass,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases e : b i with
  | true => simp [swapFree,fixAt,Coin.inspect,Active.word,Coin.inspected,e]
  | false =>
    simp only [swapFree,fixAt,Coin.inspect,Active.word,Coin.inspected,mem_filter,mem_univ,e,
      Bool.false_eq_true,and_false,if_false,h.eq]
    ring

/-- Integrate an arbitrary statistic, including the full conditional play (eq:inspect). -/
theorem resample (f : Sample n X Y → ℝ) :
    expect (copies n G) (fun z => maskProb a q b z *
      expect (copies n H) (fun y => f (fixAt (Coin.inspected b) z y))) =
    expect (copies n G) (fun z => maskProb a q b z * f z) := by
  let F := fun p : Sample n X Y × Sample n X Y =>
    prob (copies n G) p.1 * maskProb a q b p.1 * prob (copies n H) p.2 * f p.1
  let σ := Involutive.toPerm _ (swap_inv (X:=X) (Y:=Y) (Coin.inspected b))
  have e := Equiv.sum_comp σ F
  have he (p) : F (σ p) =
      prob (copies n G) p.1 * maskProb a q b p.1 * prob (copies n H) p.2 * f (fixAt (Coin.inspected b) p.1 p.2) :=
    congrArg (· * f (fixAt (Coin.inspected b) p.1 p.2)) (h.preserve b p)
  have hn : ∑ y : Sample n X Y, prob (copies n H) y = 1 := by
    simpa only [Independent.expect,mul_one] using expect_const (copies n H) (fun _ => h.total) 1
  simp only [he] at e
  simp only [F,Fintype.sum_prod_type] at e
  simp only [← Finset.sum_mul,← Finset.mul_sum,hn,mul_one] at e
  simp only [Independent.expect,Finset.mul_sum]
  simpa only [mul_assoc,Finset.mul_sum] using e

end SkipLaw
end MIPStar.GapFormal.ScalePrice
