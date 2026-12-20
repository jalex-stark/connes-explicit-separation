import Connes.GapFormal.LawCovariance

/-! PRODUCT_CODE.md §2. The same strategy remains perfect at every supported pair. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}

variable (G : Game X Y A B)

variable {p : Corr X Y A B}

/-- Success on a fixed pair of questions (PRODUCT_CODE.md §2). -/
def score (G : Game X Y A B) (p : Corr X Y A B) (x : X) (y : Y) :=
  ∑ a, ∑ b, if G.V x y a b then p x y a b else 0

/-- A perfect correlation succeeds on every pair of positive mass (PRODUCT_CODE.md §2). -/
lemma supported (ht : G.total ≠ 0) (hp : p.IsProb) (h : G.winProb p = 1)
    {x : X} {y : Y} (k : G.μ x y ≠ 0) : score G p x y = 1 := by
  let w (x : X) (y : Y) := G.μ x y*(1-score G p x y)
  have hw (x y) : 0 ≤ w x y := mul_nonneg (G.μ_nonneg _ _)
    (sub_nonneg.mpr (G.winSum_mem hp x y).2)
  have e : ∑ x, ∑ y, w x y = 0 := by
    simp only [w,mul_sub,mul_one,sum_sub_distrib,G.sum_μ ht]
    exact sub_eq_zero.mpr h.symm
  have hx := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg
    (fun y _ => hw x y))).mp e x (mem_univ _)
  have hy := (sum_eq_zero_iff_of_nonneg (fun y _ => hw x y)).mp hx y (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left k)).symm

/-- Both verifiers have the same score on the original support (PRODUCT_CODE.md §2). -/
lemma same (x : X) (y : Y) (k : G.μ x y ≠ 0) :
    score (half G) p x y = score G p x y := by simp only [score,half,if_neg k]

/-- A perfect correlation remains perfect after mixing (PRODUCT_CODE.md §2). -/
lemma transfer (ht : G.total ≠ 0) (hp : p.IsProb) (h : G.winProb p = 1) :
    (half G).winProb p = 1 := by
  have e (x : X) (y : Y) : score (half G) p x y = 1 := by
    by_cases k : G.μ x y = 0
    · simpa only [score,half,if_pos k,if_true] using hp.sum_eq_one x y
    · exact (same G x y k).trans (supported G ht hp h k)
  change avg (half G) (score (half G) p) = 1
  rw [show score (half G) p = fun _ _ => 1 from funext fun x => funext (e x)]
  exact avg_const _ ((total_half G ht).trans_ne one_ne_zero) _

#print axioms supported
#print axioms transfer
end MIPStar.GapFormal.Law
