import Connes.GapFormal.FactorSchedule
import Connes.GapFormal.WeightedGame
import Connes.GapFormal.ProductRoots

/-! PRODUCT_CODE.md §4 and correl.tex, eq:update. The final repetition after the
change of law, allowing any predetermined sequence of comparison games. -/
noncomputable section
namespace MIPStar.GapFormal
set_option maxHeartbeats 1800000

/-- Supply all four game hypotheses at the weights of PRODUCT_CODE.md §4. -/
theorem Law.threeFifths_bounds {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : Game X Y A B)
    (cmp : Comparison G) (hq : G.qValue ≤ 1 - (79/80)/1024) (hc : G.coValue = 1) :
    Comparison (Law.threeFifths G) ∧ Correlation (Law.threeFifths G) (3/5) ∧
    (Law.threeFifths G).qValue ≤ 1 - (3/5)*((79/80)/1024) ∧
    (Law.threeFifths G).coValue = 1 := by
  let r : Set.Icc (0:ℝ) 1 := ⟨3/5,by norm_num,by norm_num⟩
  have ht := Connes.Amplify.nonzero_of_perfect G hc
  have c := Law.weighted_correlation G r (Law.unit G) ht
  rw [mul_one] at c
  exact ⟨Law.weighted_compare G r cmp,c,Law.weighted_finite G r ht hq,
    Law.weighted_perfect G r hc⟩

/-- The terminal exponent in PRODUCT_CODE.md §4 gives a strict bound below one half. -/
lemma product_terminal_rate :
    Real.exp (-((3/5)*((79/80)/1024)*1216707876/1000000)) ≤ Real.exp (-(704/1000)) ∧
    Real.exp (-(704/1000)) < 1/2 := by
  refine ⟨Real.exp_le_exp.mpr (by norm_num),?_⟩
  rw [← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num),Real.log_exp,
    Real.log_div (by norm_num) (by norm_num),Real.log_one]
  linarith only [Real.log_two_lt_d9]

/-- Apply the sharp schedule of PRODUCT_CODE.md §4 to the actual joint strategy.
The reduced games may include transposed factors. -/
theorem product_code_sharp {X Y A B : Fin 15000 → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i))
    (cmp : ∀ i, Comparison (G i))
    (hq : ∀ i, (G i).qValue ≤ 1 - (79/80)/1024)
    (hc : ∀ i, (G i).coValue = 1) :
    (Independent.game (fun i => Law.threeFifths (G i))).coValue = 1 ∧
    (Independent.game (fun i => Law.threeFifths (G i))).qValue ≤
      Real.exp (-(704/1000)) ∧
    (Independent.game (fun i => Law.threeFifths (G i))).qValue < 1/2 := by
  have k := fun i => Law.threeFifths_bounds (G i) (cmp i) (hq i) (hc i)
  have t := Independent.certified_product (a:=5) (b:=1) (g:=1216707876)
    (fun i => Law.threeFifths (G i)) (fun i => (k i).1) (fun i => (k i).2.1)
    (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < (3/5)*((79/80)/1024))
    (fun i => (k i).2.2.1) (fun i => (k i).2.2.2)
    (by decide) (by norm_num) (by decide) fun _ _ h m _ l => ProductSchedule.bound h m l
  have y := t.2.trans product_terminal_rate.1
  exact ⟨t.1,y,y.trans_lt product_terminal_rate.2⟩

#print axioms Law.threeFifths_bounds
#print axioms product_terminal_rate
#print axioms product_code_sharp
end MIPStar.GapFormal
