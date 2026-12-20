import Connes.LowerBd.FiveForm

/-!
# Signed words and conditioning the distinguished position
-/

namespace MIPStar.LowerBd.Five
noncomputable section
open Finset

/-- The five proposed answers. -/
abbrev Signs := J → Fin 2

/-- A relabeling of the five questions. -/
abbrev Perm := Equiv.Perm J

variable {V : Type*} [AddCommGroup V]

/-- Change the sign of one letter. -/
def toggle (i : J) (s : Signs) : Signs := fun j => if j = i then 1 - s j else s j

theorem toggle_inv (i : J) : Function.Involutive (toggle i) := by
  intro s
  funext j
  by_cases e : j = i
  · simp only [toggle, e, ite_true, sub_sub_cancel]
  · simp only [toggle, e, ite_false]

/-- Give each generator the sign of the proposed answer. -/
def Letters.sign (X : Letters V) (s : Signs) : Letters V where
  op j u := if s j = 0 then X.op j u else -X.op j u
  inv j u := by
    by_cases h : s j = 0
    · simp only [if_pos h, X.inv]
    · simp only [if_neg h, X.neg, X.inv, neg_neg]
  neg j u := by
    split <;> rw [X.neg]

variable {F : Form V} {X : Letters V}

theorem Sym.sign (h : Sym F X) (s : Signs) : Sym F (X.sign s) := by
  intro j u v
  by_cases e : s j = 0
  · simp only [Letters.sign, if_pos e, h j]
  · simp only [Letters.sign, if_neg e, F.neg, F.neg', h j]

theorem Letters.toggle_op (X : Letters V) (i : J) (s : Signs) (v : V) :
    (X.sign (toggle i s)).op i v = -(X.sign s).op i v := by
  have e : s i = 0 ∨ s i = 1 := by omega
  rcases e with e | e <;> simp [Letters.sign, toggle, e]

theorem Letters.toggle_act (X : Letters V) (i : J) (s : Signs) (w : Word) (u : V) :
    act (X.sign (toggle i s)) w u =
      if Odd (w.count i) then -act (X.sign s) w u else act (X.sign s) w u := by
  induction w with
  | nil => simp [act]
  | cons j w ih =>
    rw [act, act, ih, List.count_cons]
    by_cases e : j = i
    · subst j
      rw [X.toggle_op]
      by_cases o : Odd (w.count i) <;> simp [Nat.odd_add_one, o, (X.sign s).neg]
    · have he (v : V) : (X.sign (toggle i s)).op j v = (X.sign s).op j v := by
        simp only [Letters.sign, toggle, if_neg e]
      rw [he]
      by_cases o : Odd (w.count i) <;> simp [e, o, (X.sign s).neg]

theorem parity_zero (F : Form V) (X : Letters V) (u : V) (π : Perm) (w : Word)
    (ho : ∃ j, Odd (w.count j)) :
    ∑ s, F.b u (act (X.sign s) (w.map π) u) = 0 := by
  obtain ⟨i, hi⟩ := ho
  let f (s : Signs) := F.b u (act (X.sign s) (w.map π) u)
  have hf (s : Signs) : f (toggle (π i) s) = -f s := by
    unfold f
    rw [X.toggle_act, List.count_map_of_injective _ _ π.injective, if_pos hi, F.neg']
  have he : (∑ s, f (toggle (π i) s)) = ∑ s, f s :=
    Equiv.sum_comp ((toggle_inv (π i)).toPerm _) f
  simp only [hf, sum_neg_distrib] at he
  change ∑ s, f s = 0
  linarith only [he]

end
end MIPStar.LowerBd.Five
