module

public import Connes.Weighted.Shears
public import Connes.Weighted.Endpoints

@[expose] public section
/-! The short explicit walks in the certificate also work for the
right-weighted errors. Suffix displacements cost at most 19 letter
displacements. -/

namespace MIPStar.Connes.Weighted

open RootSOS RootSOS.Witness Crown ThomGame.Analysis FiveSharp

theorem red_length (w : Word) : (red w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    have hp (v : Word) : (push i v).length ≤ v.length + 1 := by
      cases v with
      | nil => exact le_rfl
      | cons j v => rw [push]; split <;> simp; omega
    exact (hp (red w)).trans (Nat.succ_le_succ ih)

theorem law_length (i : Fin 6) (j : ℕ) : (law i j).length ≤ 5 := by
  unfold law
  dsimp only
  split <;> simp [wc]

theorem ins_length (t : ℕ) : (ins t).length ≤ 5 := by
  unfold ins
  dsimp only
  rw [List.length_append, Nat.add_comm, ← List.length_append, List.take_append_drop]
  split
  · rw [rev, List.length_map, List.length_reverse]
    exact law_length _ _
  · exact law_length _ _

theorem move_length (w : Word) (t : ℕ) : (move w t).length ≤ w.length + 5 := by
  apply (red_length _).trans
  rw [List.length_append, List.length_append, List.length_take, List.length_drop]
  have h := ins_length t
  omega

theorem walk_length (w : Word) (c n : ℕ) : (walk w c n).length ≤ w.length + 5*n := by
  induction n generalizing c with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    exact (move_length _ _).trans (by have h := ih (c >>> 13); omega)

theorem product_length (i j : ℕ) : (cert.product i j).length ≤ 4 := by
  apply (red_length _).trans
  rw [List.length_append, rev, List.length_map, List.length_reverse]
  exact Nat.add_le_add (ShearSharp.basis_length _) (ShearSharp.basis_length _)

namespace Basic

variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d} (h : Basic B D ε)
include h

theorem moved_word (w : Word) : disp (ev B.shears w) D ≤ w.length * (12*ε) := by
  induction w with
  | nil => simp [ev_nil, disp_one]
  | cons i w ih =>
    have hi : disp (letter B.shears i) D ≤ 12*ε := by
      unfold letter
      split
      · exact h.moveShears _
      split
      · rw [disp_inv]; exact h.moveShears _
      · rw [disp_one]; linarith only [h.pos]
    rw [ev_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (disp_mul _ _ _).trans (add_le_add hi ih)

theorem moved_short (w : Word) (hw : w.length ≤ 19) :
    disp (ev B.shears w) D ≤ 228*ε := by
  have hl : (w.length : ℝ) ≤ 19 := by exact_mod_cast hw
  exact (h.moved_word w).trans ((mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 12*ε by linarith only [h.pos])).trans_eq (by ring))

theorem inserted (t : ℕ) : WeightedNear D (2^21*ε+456*ε) (ev B.shears (ins t)) 1 := by
  have rotate (w : Word) (k : ℕ) (hw : w.length ≤ 5)
      (a : WeightedNear D (2^21*ε) (ev B.shears w) 1) :
      WeightedNear D (2^21*ε+456*ε)
        (ev B.shears (w.drop k ++ w.take k)) 1 := by
    have ht := (a.left (ev B.shears (w.take k))⁻¹).right (ev B.shears (w.take k))
    have ht' : ev B.shears w = ev B.shears (w.take k) * ev B.shears (w.drop k) := by
      rw [← ev_append, List.take_append_drop]
    rw [ht', inv_mul_cancel_left, mul_one, inv_mul_cancel] at ht
    rw [ev_append]
    exact ht.mono (by
      linarith only [h.moved_short (w.take k) (by rw [List.length_take]; omega)])
  unfold ins
  dsimp only
  split
  · refine rotate _ _ ?_ ?_
    · rw [rev, List.length_map, List.length_reverse]; exact law_length _ _
    · rw [ev_rev]
      have z (i : Fin 6) (j : ℕ) :
          WeightedNear D (2^21*ε) (ev B.shears (law i j))⁻¹ 1 := by
        have u := (h.relator i j).symm.left (ev B.shears (law i j))⁻¹
        rwa [mul_one, inv_mul_cancel] at u
      exact z _ _
  · exact rotate _ _ (law_length _ _) (h.relator _ _)

theorem moved_once (w : Word) (t : ℕ) (hw : w.length ≤ 19) :
    WeightedNear D (2^22*ε) (ev B.shears (RootSOS.move w t)) (ev B.shears w) := by
  let k := t >>> 10
  have ht := ((h.inserted t).left (ev B.shears (w.take k))).right (ev B.shears (w.drop k))
  rw [mul_one, ← ev_append B.shears (w.take k) (w.drop k), List.take_append_drop] at ht
  unfold RootSOS.move
  dsimp only
  rw [ev_red, ev_append, ev_append]
  exact ht.mono (by
    linarith only [h.pos,h.moved_short (w.drop k) (by rw [List.length_drop]; omega)])

theorem moved_path (w : Word) (c n : ℕ) (hw : w.length + 5*n ≤ 19) :
    WeightedNear D (n*(2^22*ε)) (ev B.shears (walk w c n)) (ev B.shears w) := by
  induction n generalizing c with
  | zero =>
    rw [walk, Nat.cast_zero, zero_mul]
    exact WeightedNear.refl _ _
  | succ n ih =>
    rw [walk, Nat.cast_succ, add_mul, one_mul, add_comm]
    have hl := (walk_length w (c >>> 13) n).trans (by omega : w.length + 5*n ≤ 19)
    exact (h.moved_once _ (c % 8192) hl).trans (ih (c >>> 13) (by omega))

theorem endpoint_errors (p : Site) :
    WeightedNear D (2^24*ε) (endpoints B.shears p).1 (endpoints B.shears p).2 := by
  have hc : cert.count p.1 p.2 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hl := product_length p.1 p.2
  have ht := h.moved_path (cert.product p.1 p.2) (cert.path p.1 p.2)
    (cert.count p.1 p.2) (by omega)
  have hu : (cert.count p.1 p.2 : ℝ) ≤ 3 := by exact_mod_cast hc
  exact ht.symm.mono (by
    linarith only [h.pos,mul_le_mul_of_nonneg_right hu (by
      linarith only [h.pos] : 0 ≤ 2^22*ε)])

#print axioms endpoint_errors

end Basic
end MIPStar.Connes.Weighted
