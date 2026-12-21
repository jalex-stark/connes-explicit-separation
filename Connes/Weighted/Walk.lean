import Connes.Weighted.Shears
import Connes.Weighted.Endpoints

/-! The short explicit walks in the certificate also work for the
right-weighted errors. Suffix displacements cost at most 19 letter
displacements. -/

namespace MIPStar.Connes.Weighted

open RootSOS RootSOS.Witness Crown AltPort FiveSharp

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

end Basic
end MIPStar.Connes.Weighted
