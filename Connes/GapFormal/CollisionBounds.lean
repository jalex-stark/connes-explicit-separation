import Connes.GapFormal.OrderedBlocks

/-! Dinur/paper/costpacked.tex, averaging over a challenge and a
hash index. Different inputs can collide only if both tests agree. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Finset
set_option maxHeartbeats 1100000

variable {Z H P A B : Type} [Fintype Z] [Fintype H] [DecidableEq A] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}

/-- Only a bound for each ordered pair of distinct inputs is needed (sec:packed). -/
def Collision (μ : Draw Z) (f : Z → P → A) (δ : ℝ) : Prop :=
  ∀ i j, i ≠ j → μ.E (fun z => if f z i = f z j then 1 else 0) ≤ δ

/-- Pair the two reports at independent challenge and hash indices (sec:packed). -/
def jointLabel (f : Z → P → A) (g : H → P → B) (z : Z × H) (p : P) :=
  (f z.1 p,g z.2 p)

variable [DecidableEq P]

/-- Bound the expected contribution of a distinct colliding pair (sec:packed). -/
lemma Collision.pay (e : Collision μ f δ) (hd : 0 ≤ δ) (i j : P) {v : ℝ} (hv : 0 ≤ v) :
    μ.E (fun z => if i ≠ j ∧ f z i = f z j then v else 0) ≤ δ*v := by
  by_cases h : i = j
  · simp only [h,ne_eq,not_true_eq_false,false_and,if_false,Draw.const]
    exact mul_nonneg hd hv
  · have he := mul_le_mul_of_nonneg_right (e i j h) hv
    rw [← μ.scale'] at he
    simpa only [h,ne_eq,not_false_eq_true,true_and,ite_mul,one_mul,zero_mul] using he

omit [DecidableEq P] in
/-- Independent tests of equality multiply the two collision bounds (sec:packed). -/
theorem Collision.product (e : Collision μ f δ) (h : Collision ν g χ)
    (hc : 0 ≤ χ) : Collision (μ.product ν) (jointLabel f g) (χ*δ) := by
  intro i j hij
  have hp (z) : ν.E (fun w =>
      if jointLabel f g (z,w) i = jointLabel f g (z,w) j then 1 else 0) ≤
      χ*(if f z i = f z j then 1 else 0) := by
    by_cases eq : f z i = f z j
    · simpa [jointLabel,eq] using h i j hij
    · simp [jointLabel,eq,Draw.const]
  rw [Draw.product_E]
  refine (μ.mono hp).trans ?_
  rw [μ.scale]
  exact mul_le_mul_of_nonneg_left (e i j hij) hc

omit [Fintype Z] in
/-- With the challenge fixed, drop its equality and keep the independent hash constraint. The
vector may depend arbitrarily on the challenge (sec:packed). -/
lemma Collision.fixed (h : Collision ν g χ) (hc : 0 ≤ χ) (f : Z → P → A) (z : Z)
    (i j : P) {v : ℝ} (hv : 0 ≤ v) :
    ν.E (fun w => if i ≠ j ∧ jointLabel f g (z,w) i = jointLabel f g (z,w) j
      then v else 0) ≤ χ*v := by
  refine le_trans (ν.mono ?_) (h.pay hc i j hv)
  intro w
  simp only [jointLabel,Prod.mk.injEq]
  split
  · rename_i he
    rw [if_pos ⟨he.1,he.2.2⟩]
  · split <;> first | exact le_rfl | exact hv

#print axioms Collision.pay
#print axioms Collision.product
#print axioms Collision.fixed
end MIPStar.GapFormal.HS
