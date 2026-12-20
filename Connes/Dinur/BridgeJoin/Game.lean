import Connes.Dinur.BridgeJoin.Unit
import LeanMipstar.Game.Basic

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Instantiate the finite model and the game-value definition in the
host project. The comparison law may be arbitrary with nonzero mass. -/

variable {X Y A B U V : Type} [Fintype A] [Fintype B]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {p : ℝ} {α : X → ℝ} {β : Y → ℝ} {m : X → Y → A → B → ℝ}
  (T : Transfer U V p α β m)

def povm (P : Projectors A U) : POVM A U where
  E := P.E
  posSemidef a := (P.pos a).posSemidef
  sum_eq_one := P.sum

def Transfer.strategy (hp : 0 < p) : QStrategy X Y A B U V where
  ψ := T.unit
  norm_ψ := T.unit_norm hp
  alice x := povm (T.P x)
  bob y := povm (T.Q y)

theorem Transfer.projective (hp : 0 < p) : (T.strategy hp).IsProjective :=
  ⟨fun x a => (T.P x).proj a, fun y b => (T.Q y).proj b⟩

def reject (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) := !(G.V x y a b)

variable [Fintype X] [Fintype Y] (G : Game X Y A B)

theorem Transfer.loss (hp : 0 < p) (hG : G.total ≠ 0) :
    (∑ x, ∑ y, G.μ x y * event T.ξ (T.P x) (T.Q y) (reject G x y)) =
      p * (1 - G.winProb (T.strategy hp).corr) := by
  have hxy (x : X) (y : Y) :
      event T.ξ (T.P x) (T.Q y) (reject G x y) =
        p * (1 - ∑ a, ∑ b, if G.V x y a b then (T.strategy hp).corr x y a b else 0) := by
    rw [T.unit_eval hp]
    unfold reject
    rw [complement, T.unit_sq hp]
    rfl
  simp_rw [hxy, mul_left_comm (G.μ _ _) p, ← Finset.mul_sum]
  congr 1
  simp only [mul_sub, mul_one, sum_sub_distrib, G.sum_μ hG, Game.winProb]

def price (α : X → ℝ) (β : Y → ℝ) (d : X → Y → ℝ) :=
  ∑ x, ∑ y, G.μ x y * (cost (α x) (β y) (d x y)) ^ 2

theorem price_nn (α : X → ℝ) (β : Y → ℝ) (d : X → Y → ℝ) :
    0 ≤ price G α β d :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (G.μ_nonneg x y) (sq_nonneg _)

theorem of_certificate {δ s : ℝ} (hG : G.total ≠ 0)
    (hδ : 0 < δ) (hval : G.qValue ≤ 1 - δ)
    {α : X → ℝ} {β : Y → ℝ} {d : X → Y → ℝ}
    (h : Certificate A B α β d (reject G) s) :
    s ≤ price G α β d / (δ + price G α β d) := by
  obtain ⟨U,V,_,_,_,_,p,m,⟨Z⟩,hs,hp,hf⟩ := h
  have hc := price_nn G α β d
  refine hs.trans ?_
  rcases Z.nn.eq_or_lt with he | he
  · rw [← he]
    exact div_nonneg hc (add_nonneg hδ.le hc)
  have loss : δ * p ≤ price G α β d * (1-p) := by
    calc
      _ ≤ p * (1 - G.winProb (Z.strategy he).corr) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith only [(G.le_qValue (Z.strategy he)).trans hval]) he.le
      _ = _ := (Z.loss G he hG).symm
      _ ≤ _ := by
        unfold price
        simp only [Finset.sum_mul, mul_assoc]
        exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (Z.fail_sq hp x y _ (hf x y)) (G.μ_nonneg _ _)
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hδ hc)).mpr
  linarith only [loss]

/-- Every strategy of the amplified game supplies a finite certificate.
No assumption that the strategy is a product across positions. -/
theorem amplify {I J O P : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    (H : Game I J O P) {δ : ℝ} (hG : G.total ≠ 0)
    (hδ : 0 < δ) (hval : G.qValue ≤ 1 - δ)
    {α : X → ℝ} {β : Y → ℝ} {d : X → Y → ℝ}
    (h : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
          (S : QStrategy I J O P ι κ), Certificate A B α β d (reject G) (H.winProb S.corr)) :
    H.qValue ≤ price G α β d / (δ + price G α β d) := by
  have ht := price_nn G α β d
  exact H.qValue_le (div_nonneg ht (add_nonneg hδ.le ht)) fun ι κ _ _ _ _ S =>
    of_certificate G hG hδ hval (h ι κ S)

#print axioms Transfer.projective
#print axioms Transfer.loss
#print axioms amplify
end MIPStar.Connes.Dinur.BridgeJoin
