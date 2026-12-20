import Connes.Dinur.BridgeJoin.Readout

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The exact likelihood-ratio step. Exchange the two independent prior
index laws with the two independent seed laws *before* weighting by any
answers. In particular no assertion of independence given an answer or
a success is needed. -/

variable {L R I J K : Type} [Fintype L] [Fintype R] [Fintype I] [Fintype J] [Fintype K]

theorem interchange (p : I → ℝ) (q : J → ℝ) (z : K → I → J → ℝ) :
    (∑ k, ∑ i, p i * ∑ j, q j * z k i j) =
    ∑ i, p i * ∑ j, q j * ∑ k, z k i j := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem reverse_four (z : L → R → I → J → ℝ) :
    (∑ l, ∑ r, ∑ i, ∑ j, z l r i j) =
    ∑ i, ∑ j, ∑ l, ∑ r, z l r i j := by
  let f : (L × R) → (I × J) → ℝ := fun x y => z x.1 x.2 y.1 y.2
  simpa only [f, Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := f))

theorem reweight {p : L → ℝ} {q : R → ℝ} {r : I → ℝ} {s : J → ℝ}
    {m : L → I → ℝ} {n : R → J → ℝ} {a : I → L → ℝ} {b : J → R → ℝ}
    (ha : ∀ l i, p l * m l i = r i * a i l) (hb : ∀ u j, q u * n u j = s j * b j u)
    (z : L → R → I → J → ℝ) :
    (∑ l, p l * ∑ u, q u * ∑ i, m l i * ∑ j, n u j * z l u i j) =
      ∑ i, r i * ∑ j, s j * ∑ l, a i l * ∑ u, b j u * z l u i j := by
  simp only [Finset.mul_sum]
  rw [reverse_four]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun u _ => ?_
  calc
    _ = (p l * m l i) * (q u * n u j) * z l u i j := by ring
    _ = _ := by rw [ha, hb]; ring

/-- On the same side, go from the conditional law of the index at fixed
seed to the conditional law of the seed at fixed index. -/
def Tilt {F X : Type} [DecidableEq I] (H : Scheme F L X I)
    (a : F → X → I → L → ℝ) : Prop :=
  ∀ f x l i, H.seed f l * H.hit f x l i = H.base f i * a f x i l

#print axioms reweight
end MIPStar.Connes.Dinur.BridgeJoin
