import Connes.LowerBd.FiveCheck
import Connes.LowerBd.FiveCosets

/-!
# A forced loss for general reflected binary measurements

The hypotheses below use only forms. They will be constructed from the
trusted commuting strategy, with a common dilation for all five questions.
-/

namespace MIPStar.LowerBd.Five
noncomputable section
open Finset

variable {V : Type*} [AddCommGroup V] {F : Form V} {X : Letters V}

theorem Sym.form_add (h : Sym F X) (w : Word) (u x y : V) :
    F.b u (act X w (x+y)) = F.b u (act X w x) + F.b u (act X w y) := by
  rw [F.symm u, h.reverse, F.add, ← h.reverse, ← h.reverse, F.symm _ u, F.symm _ u]

theorem Sym.form_sub (h : Sym F X) (w : Word) (u x y : V) :
    F.b u (act X w (x-y)) = F.b u (act X w x) - F.b u (act X w y) := by
  rw [sub_eq_add_neg, h.form_add, act_neg, F.neg', sub_eq_add_neg]

theorem Sym.difference (h : Sym F X) (w : Word) (u p : V) :
    F.b (u-p) (act X w (u-p)) - 4 * F.b u (act X w u) =
      F.b (u+p) (act X w (u+p)) - 2 * F.b (u+p) (act X w u) -
      2 * F.b u (act X w (u+p)) := by
  simp only [F.sub, F.add, h.form_add, h.form_sub]
  ring

theorem Sym.approx (h : Sym F X) (w : Word) (u p : V) :
    |F.b (u-p) (act X w (u-p)) - 4 * F.b u (act X w u)| ≤
      (1/50000)*F.b u u + 200001*F.b (u+p) (u+p) := by
  rw [h.difference]
  have h₁ := F.estimate (act X w u) (u+p) 100000
  have h₂ := F.estimate u (act X w (u+p)) 100000
  rw [h.iso, F.symm _ (u+p)] at h₁
  rw [h.iso] at h₂
  have e := abs_le.mp (h.bounded w (u+p))
  norm_num only [Int.cast_ofNat] at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith only [e.1, e.2, (abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₂).1, (abs_le.mp h₂).2]

/-- The state, the signed family and all the reply effects. Only Bob's
decomposition of the common form may depend on the proposed assignment. -/
structure Experiment (V D : Type*) [AddCommGroup V] [Fintype D] (L : ℝ) where
  X : Letters V
  sub : ∀ j v w, X.op j (v-w) = X.op j v - X.op j w
  u : V
  base : Form V
  unit : base.b u u = 1
  form : Signs → D → Form V
  total : ∀ (s : Signs) (v w : V), ∑ d, (form s d).b v w = base.b v w
  good : ∀ s d, Sym (form s d) X
  pick : Signs → D → J
  budget : ∀ s, ∑ d,
    (form s d).b (u + (X.sign s).op (pick s d) u)
      (u + (X.sign s).op (pick s d) u) ≤ 20 * L

namespace Experiment

variable {D : Type*} [Fintype D] {L : ℝ} (S : Experiment V D L)

/-- Double the vector projected onto the opposite eigenspace. -/
def post (s : Signs) (d : D) : V := S.u - (S.X.sign s).op (S.pick s d) S.u

/-- The failed-answer vector. -/
def err (s : Signs) (d : D) : V := S.u + (S.X.sign s).op (S.pick s d) S.u

theorem err_le (s : Signs) :
    ∑ d, (S.form s d).b (S.err s d) (S.err s d) ≤ 20 * L := S.budget s

theorem reflect_sub (s : Signs) (i : J) (v w : V) :
    (S.X.sign s).op i (v-w) = (S.X.sign s).op i v - (S.X.sign s).op i w := by
  by_cases h : s i = 0 <;> simp only [Letters.sign, h, ite_true, ite_false, S.sub]
  abel

theorem post_neg (s : Signs) (d : D) :
    (S.X.sign s).op (S.pick s d) (S.post s d) = - S.post s d := by
  have h := (S.X.sign s).inv (S.pick s d) S.u
  unfold post
  rw [S.reflect_sub s (S.pick s d), h, neg_sub]

theorem post_energy (s : Signs) (d : D) :
    (S.form s d).b (S.post s d) (S.post s d) =
      4 * (S.form s d).b S.u S.u - (S.form s d).b (S.err s d) (S.err s d) := by
  have h := ((S.good s d).sign s).iso [S.pick s d] S.u
  rw [act, act] at h
  simp only [post, err, Form.add, Form.add', Form.sub, Form.sub', h]
  ring

/-- Average without dividing by the number of terms. -/
def moment (w : Word) : ℝ :=
  ∑ s, ∑ d, branch (S.form s d) (S.X.sign s) (S.post s d) (S.pick s d) w

theorem moment_law : Law S.moment :=
  law_sum (fun s w => ∑ d,
    branch (S.form s d) (S.X.sign s) (S.post s d) (S.pick s d) w) fun s =>
    law_sum (fun d => branch (S.form s d) (S.X.sign s) (S.post s d) (S.pick s d)) fun d =>
    branch_law _ _ _ _ ((S.good s d).sign s) (S.post_neg s d)

theorem moment_gram : Gram S.moment :=
  gram_sum (fun s w => ∑ d,
    branch (S.form s d) (S.X.sign s) (S.post s d) (S.pick s d) w) fun s =>
    gram_sum (fun d => branch (S.form s d) (S.X.sign s) (S.post s d) (S.pick s d)) fun d =>
    branch_gram _ _ _ _ ((S.good s d).sign s)

theorem moment_abs (w : Word) : |S.moment w| ≤ S.moment [] := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s _
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun d _ => branch_abs _ _ _ _ ((S.good s d).sign s) w

theorem moment_empty : 24*32*(4-20*L) ≤ S.moment [] := by
  have h (s : Signs) := S.err_le s
  have e := sum_le_sum (s := univ) fun s _ => h s
  rw [sum_const, card_univ, sign_count, nsmul_eq_mul, Nat.cast_ofNat] at e
  simp only [moment, branch_empty, S.post_energy, ← mul_sum, sum_sub_distrib,
    S.total, S.unit, sum_const, card_univ, sign_count, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [e]

/-- A common bound on the absolute value of every parity sum. -/
def allowance (L : ℝ) : ℝ := 120 * 32 * (1/50000 + 200001 * (20 * L))

theorem replace_post (s : Signs) (w : Word) :
    |(∑ d, (S.form s d).b (S.post s d) (act (S.X.sign s) w (S.post s d)))
      - 4*S.base.b S.u (act (S.X.sign s) w S.u)| ≤ 1/50000 + 200001*(20*L) := by
  rw [← S.total s, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun d _ => ((S.good s d).sign s).approx w S.u
    ((S.X.sign s).op (S.pick s d) S.u)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, S.total, S.unit, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (S.err_le s) (by norm_num))

theorem moment_swap (w : Word) :
    ∑ j : J, S.moment (w.map (Equiv.swap 0 j)) =
      ∑ π : Perm, ∑ s, ∑ d, (S.form s d).b (S.post s d)
        (act (S.X.sign s) (w.map π) (S.post s d)) := by
  unfold moment
  rw [sum_comm, sum_comm (γ := Perm)]
  apply sum_congr rfl
  intro s _
  rw [sum_comm, sum_comm (γ := Perm)]
  exact sum_congr rfl fun d _ => branch_sum _ _ _ _ w

theorem moment_parity (w : Word) (ho : ∃ j, Odd (w.count j)) :
    |∑ j : J, S.moment (w.map (Equiv.swap 0 j))| ≤ allowance L := by
  rw [S.moment_swap]
  have e (π : Perm) :
      |∑ s, ∑ d, (S.form s d).b (S.post s d)
        (act (S.X.sign s) (w.map π) (S.post s d))| ≤
          32 * (1/50000 + 200001*(20*L)) := by
    have h := sum_le_sum (s := univ) fun s _ => S.replace_post s (w.map π)
    have g := (abs_sum_le_sum_abs _ _).trans h
    rw [sum_sub_distrib, ← mul_sum, parity_zero _ _ _ π w ho, mul_zero, sub_zero,
      sum_const, card_univ, sign_count, nsmul_eq_mul, Nat.cast_ofNat] at g
    exact g
  have g := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun π _ => e π)
  rw [sum_const, card_univ, perm_count, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc] at g
  exact g

theorem bounds : Bounds S.moment (allowance L) :=
  ⟨S.moment_law, S.moment_abs, S.moment_parity, S.moment_gram⟩

/-- Incompatible sign proposals force an explicit loss. -/
theorem cost (hl : 0 ≤ L) (S : Experiment V D L) : 1 ≤ 200000000000 * L := by
  have he : 0 ≤ allowance L := by unfold allowance; positivity
  have h := certificate S.bounds he
  unfold allowance at h
  linarith only [S.moment_empty, h, hl]

end Experiment
end
end MIPStar.LowerBd.Five
