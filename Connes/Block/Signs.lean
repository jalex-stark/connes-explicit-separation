module

public import Connes.Block.Retained
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
/-! Independent signs separate the second algebra's central projections without
assuming they commute with the first partition. This is NORMALIZATION.md (6). -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound ConnesDrift Finset
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} {d : ℕ}

/-- A single coordinate of a uniform sign vector. -/
def sig (s : I → Bool) (i : I) : ℝ := if s i then 1 else -1

theorem sig_sq (s : I → Bool) (i : I) : sig s i * sig s i = 1 := by
  cases h : s i <;> norm_num [sig,h]

private def flipSign (i : I) : (I → Bool) ≃ (I → Bool) :=
  let t := fun (s : I → Bool) (j : I) => if j = i then !(s j) else s j
  have ht : Function.Involutive t := by
    intro s
    funext j
    by_cases h : j = i <;> simp [t,h]
  ⟨t,t,ht,ht⟩

theorem sig_cov [Fintype I] (i j : I) :
    (𝔼 s : I → Bool, sig s i * sig s j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [sig_sq]
  rw [ite_eq_right h]
  have he : (𝔼 s : I → Bool, sig s i * sig s j) = -(𝔼 s : I → Bool, sig s i * sig s j) := by
    rw [← expect_neg_distrib]
    apply Fintype.expect_equiv (flipSign i)
    intro s
    have hi : sig (flipSign i s) i = - sig s i := by
      cases e : s i <;> simp [flipSign,sig,e]
    have hj : sig (flipSign i s) j = sig s j := by simp [flipSign,sig,Ne.symm h]
    rw [hi,hj,neg_mul,neg_neg]
  linarith

theorem ip_sum_left [Fintype I] (x : I → M d) (y : M d) :
    ip (∑ i, x i) y = ∑ i, ip (x i) y := by
  rw [ip_comm,ip_sum]
  exact sum_congr rfl fun i _ => ip_comm _ _

theorem q_signed [Fintype I] (x : I → M d) :
    (𝔼 s : I → Bool, q (∑ i, sig s i • x i)) = ∑ i, q (x i) := by
  have e (s : I → Bool) :
      q (∑ i, sig s i • x i) = ∑ i, ∑ j, (sig s i * sig s j) * ip (x i) (x j) := by
    rw [← ip_self,ip_sum_left]
    simp only [ip_sum,ip_smul_left,ip_smul,mul_assoc]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [e,expect_sum_comm,← expect_mul,sig_cov]
  exact sum_congr rfl fun i _ => by simp [ip_self]

variable {A B : Alg d} (Q : Resolution B)

/-- Signed sum of the second central partition. -/
def signed (s : Q.I → Bool) := Q.diag (sig s)

theorem signed_unit (s : Q.I → Bool) : signed Q s ∈ unitsOf B :=
  ⟨Q.diag_mem _,Q.diag_unit _ (sig_sq s)⟩

theorem signed_q (x y : M d) :
    (𝔼 s : Q.I → Bool, q (x * signed Q s * y)) = ∑ k, q (x * Q.p k * y) := by
  simpa only [signed, Resolution.diag, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc] using q_signed (fun k => x * Q.p k * y)

theorem choose_mean {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a, f a ≤ 𝔼 b, f b := by
  obtain ⟨a,_,h⟩ := exists_min_image univ f univ_nonempty
  exact ⟨a,le_expect univ_nonempty h⟩

variable [NeZero d] {F : Frame A} (W : Weights F)

/-- The mass sum with an arbitrary real cost on ordered pairs of labels. -/
def cost (v : M d) (f : W.res.I → W.res.I → ℝ) : ℝ :=
  ∑ i, ∑ j, W.mass v i j * f i j

theorem downhill_loss {v : M d} (hv : v ∈ unitary (M d)) :
    cost W v (fun i j => drop (W.height i) (W.height j)) ≤ F.D v := by
  rw [W.loss hv]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (W.bounds hv i j).1

theorem uphill_loss {v : M d} (hv : v ∈ unitary (M d)) :
    F.D vᴴ ≤ F.D v + cost W v (fun i j => drop (W.height j) (W.height i)) := by
  rw [W.loss (unit_adj hv),W.loss hv,sum_comm]
  simp only [cost,← sum_add_distrib,W.mass_adj]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (W.bounds hv i j).2

/-- Average the costs after inserting signs between the two noncommuting partitions. -/
theorem sign_cost (v : M d) (f : W.res.I → W.res.I → ℝ) :
    (𝔼 s : Q.I → Bool, cost W (v * signed Q s) f) =
    ∑ k, cost W (v * Q.p k) f := by
  simp only [cost,expect_sum_comm,← expect_mul, Weights.mass,
    ← Matrix.mul_assoc, signed_q, Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

#print axioms q_signed
#print axioms sign_cost
#print axioms uphill_loss

end
end MIPStar.Connes.Block
