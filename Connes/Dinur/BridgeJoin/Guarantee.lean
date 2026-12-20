import Connes.Dinur.BridgeJoin.Prior

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! A single witness for the comparison and extra-test applications.
The proof splits into single-play estimates before averaging over the
indices and the actual joint measurement outcomes. -/
open BridgeFiber

section
variable {X Y A B : Type} [Fintype A] [Fintype B]

def Guarantee (A B : Type) [Fintype A] [Fintype B] (α : X → ℝ) (β : Y → ℝ)
    (d : X → Y → ℝ) (bad extra : X → Y → A → B → Bool) (s : ℝ) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Fintype V) (_ : DecidableEq V)
    (p : ℝ) (m : X → Y → A → B → ℝ), Nonempty (Transfer U V p α β m) ∧
      s ≤ p ∧ p ≤ 1 ∧ (∀ x y, mass (m x y) (bad x y) ≤ d x y * (1-p)) ∧
      ∀ x y, s ≤ mass (m x y) (extra x y)

theorem Guarantee.basic {α : X → ℝ} {β : Y → ℝ} {d : X → Y → ℝ}
    {bad extra : X → Y → A → B → Bool} {s : ℝ}
    (h : Guarantee A B α β d bad extra s) :
    Certificate A B α β d bad s := by
  obtain ⟨U,V,_,_,_,_,p,m,z,hs,hp,hf,_⟩ := h
  exact ⟨U,V,_,_,_,_,p,m,z,hs,hp,hf⟩

end

variable {Ω I J O P : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O] [Fintype P]
variable {K X Y A B L R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype L] [Fintype R] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Nonempty Ω] [Nonempty I] [Nonempty J]
variable (H : Scheme (Flags Ω I J) L X I) (G : Scheme (Flags Ω I J) R Y J)
  (r : Readout (Flags Ω I J) K L R X A I O) (s : Readout (Flags Ω I J) K R L Y B J P)
  (α : Flags Ω I J → X → I → L → ℝ) (β : Flags Ω I J → Y → J → R → ℝ)
  (h : I → J → O → P → ℝ)

def score (win : I → J → O → P → Bool) := expect h fun i j o p => if win i j o p then 1 else 0

/-- Pointwise inequalities for a fixed pair of input indices and a fixed
pair of complete answer lists. -/
structure Fixed (d : X → Y → ℝ) (bad extra : X → Y → A → B → Bool)
    (win : I → J → O → P → Bool) : Prop where
  sub : ∀ i j o p, (if win i j o p then 1 else 0) ≤ chance r s i j o p
  loss : ∀ x y i j o p, joint r s α β x y (bad x y) i j o p ≤ d x y * (1 - chance r s i j o p)
  data : ∀ x y i j o p, (if win i j o p then 1 else 0) ≤ joint r s α β x y (extra x y) i j o p

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (D : Local I O ι) (E : Local J P κ) (v : ι × κ → ℂ)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
theorem corr_prob (hv : sq v = 1) : prob (corr D E v) := by
  refine ⟨fun i j o p => pair_nn v (D.pos _ _) (E.pos _ _), ?_⟩
  intro i j
  simp only [corr, ← pair_sum_r, ← pair_sum_l, D.total, E.total, pair_one,hv]

theorem guarantee [DecidableEq Ω] [DecidableEq L] [DecidableEq R] [Fintype K]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (hv : sq v = 1) (ha : Tilt H α) (hb : Tilt G β)
    (prior : Prior H G) (stable : Stable H G r s α β)
    {d : X → Y → ℝ} {bad extra : X → Y → A → B → Bool} {win : I → J → O → P → Bool}
    (fixed : Fixed r s α β d bad extra win) :
    Guarantee A B H.coeff G.coeff d bad extra (score (corr D E v) win) := by
  have hh := corr_prob D E v hv
  let μ := uniform (Flags Ω I J)
  obtain ⟨U,V,_,_,_,_,z⟩ := extract μ H G r s D E v α β hv ha hb
  refine ⟨U,V,_,_,_,_,_,_,z,?_,?_,?_,?_⟩
  · rw [play_match H G r s α β _ prior stable]
    exact expect_mono hh fixed.sub
  · rw [← pass_match]
    exact pass_le μ _ _ v hv
  · intro x y
    rw [play_match H G r s α β _ prior stable, play_joint H G r s α β _ prior stable]
    exact expect_price hh (fixed.loss x y)
  · intro x y
    rw [play_joint H G r s α β _ prior stable]
    exact expect_mono hh (fixed.data x y)

#print axioms corr_prob
#print axioms guarantee
#print axioms Guarantee.basic
end MIPStar.Connes.Dinur.BridgeJoin
