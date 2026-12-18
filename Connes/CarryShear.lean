module

public import Connes.Accel.Walk

@[expose] public section
/-! Pay the actual displacement of the last shear in a signed relator. -/
namespace MIPStar.Connes.Carry
open RootSOS RootSOS.Witness Crown ThomGame.Analysis FiveSharp Weighted Accel ConnesSeven
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d} (h : Raw B D ε)
include h

/-- Every signed relator in the stored encoding has small right-weighted error. -/
theorem relator (i : Fin 6) (t : ℕ) :
    WeightedNear D (507000*ε) (RootSOS.ev B.shears (RootSOS.law i t)) 1 := by
  have h0 := h.pos
  have a := h.shear_rows i
  have m (j : Fin 6) := (h.moveShears j).trans (show 12*ε ≤ 22000*ε by linarith)
  obtain ⟨p,q,v⟩ := a.signed (m _) (m _) (m _)
  have tail {x y : UnitaryMatrix d} {t' : ℝ}
      (u : WeightedNear D t' x y) (hy : disp y D ≤ 12*ε)
      (hu : t' ≤ 23*(22000*ε)) : WeightedNear D (507000*ε) (x*y⁻¹) 1 := by
    have w := u.right y⁻¹
    rw [mul_inv_cancel, disp_inv] at w
    exact w.mono (by linarith)
  have ti {x y : UnitaryMatrix d} (u : WeightedNear D (23*(22000*ε)) x y⁻¹)
      (hy : disp y D ≤ 12*ε) : WeightedNear D (507000*ε) (x*y) 1 := by
    have w := u.right y
    rw [inv_mul_cancel] at w
    exact w.mono (by linarith)
  have eqc (x y : UnitaryMatrix d) : RootSOS.comm x y = ck x y := (formula x y).symm
  unfold RootSOS.law
  dsimp only
  split <;> simp only [RootSOS.ev_append, RootSOS.ev_wc, RootSOS.ev_single,
    RootSOS.letter_flip, RootSOS.letter_pos, eqc]
  · exact a.ac.near.mono (by linarith)
  · exact a.bc.near.mono (by linarith)
  · exact tail a.ab.near (h.moveShears _) (by linarith)
  · exact ti p (h.moveShears _)
  · exact ti q (h.moveShears _)
  · exact tail v (h.moveShears _) le_rfl

theorem inserted (t : ℕ) : WeightedNear D (507000*ε+456*ε) (ev B.shears (ins t)) 1 := by
  have rotate (w : Word) (k : ℕ) (hw : w.length ≤ 5)
      (a : WeightedNear D (507000*ε) (ev B.shears w) 1) :
      WeightedNear D (507000*ε+456*ε)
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
          WeightedNear D (507000*ε) (ev B.shears (law i j))⁻¹ 1 := by
        have u := (relator h i j).symm.left (ev B.shears (law i j))⁻¹
        rwa [mul_one, inv_mul_cancel] at u
      exact z _ _
  · exact rotate _ _ (law_length _ _) (relator h _ _)

theorem moved_once (w : Word) (t : ℕ) (hw : w.length ≤ 19) :
    WeightedNear D (508000*ε) (ev B.shears (RootSOS.move w t)) (ev B.shears w) := by
  let k := t >>> 10
  have ht := ((inserted h t).left (ev B.shears (w.take k))).right (ev B.shears (w.drop k))
  rw [mul_one, ← ev_append B.shears (w.take k) (w.drop k), List.take_append_drop] at ht
  unfold RootSOS.move
  dsimp only
  rw [ev_red, ev_append, ev_append]
  exact ht.mono (by
    linarith only [h.pos,h.moved_short (w.drop k) (by rw [List.length_drop]; omega)])

theorem moved_path (w : Word) (c n : ℕ) (hw : w.length + 5*n ≤ 19) :
    WeightedNear D (n*(508000*ε)) (ev B.shears (walk w c n)) (ev B.shears w) := by
  induction n generalizing c with
  | zero =>
    rw [walk, Nat.cast_zero, zero_mul]
    exact WeightedNear.refl _ _
  | succ n ih =>
    rw [walk, Nat.cast_succ, add_mul, one_mul, add_comm]
    have hl := (walk_length w (c >>> 13) n).trans (by omega : w.length + 5*n ≤ 19)
    exact (moved_once h _ (c % 8192) hl).trans (ih (c >>> 13) (by omega))

theorem endpoint_errors (p : Site) :
    WeightedNear D (1524000*ε) (endpoints B.shears p).1 (endpoints B.shears p).2 := by
  have hc : cert.count p.1 p.2 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hl := product_length p.1 p.2
  have ht := moved_path h (cert.product p.1 p.2) (cert.path p.1 p.2)
    (cert.count p.1 p.2) (by omega)
  have hu : (cert.count p.1 p.2 : ℝ) ≤ 3 := by exact_mod_cast hc
  exact ht.symm.mono (by
    linarith only [h.pos,mul_le_mul_of_nonneg_right hu (by
      linarith only [h.pos] : 0 ≤ 508000*ε)])

#print axioms endpoint_errors

end MIPStar.Connes.Carry
