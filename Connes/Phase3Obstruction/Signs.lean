import Connes.Phase3Obstruction.Start

/-!
Use actual displacements when signing a shear triangle. The three
letters have displacement at most 12ε even when the triangle itself
is given at tolerance 22000ε. Compare Weighted/Shears.lean and
CarryShear.lean for the group identities and the path encoding.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort FiveSharp Weighted Accel ConnesSeven
set_option maxHeartbeats 480000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d}
variable {x y z : UnitaryMatrix d}

theorem turnNear {e : ℝ} (h : WeightedNear D e x y) (z : UnitaryMatrix d) :
    WeightedNear D (e + 2*disp z D) (ad z x) (ad z y) := by
  unfold ad
  simpa only [disp_inv] using (h.left z).right z⁻¹

theorem undoNear (h : WeightedNear D (22000*ε) (ck x z) 1)
    (hx : disp x D ≤ 12*ε) (hz : disp z D ≤ 12*ε) :
    WeightedNear D (22048*ε) (ad x⁻¹ z) z := by
  have l := h.right z
  rw [show ck x z * z = ad x z by unfold ck ad; group,one_mul] at l
  have t := turnNear l.symm x⁻¹
  rw [ad_cancel',disp_inv] at t
  exact t.mono (by linarith only [hx,hz])

theorem signTight (p : Triad D (22000*ε) x y z) (hx : disp x D ≤ 12*ε)
    (hy : disp y D ≤ 12*ε) (hz : disp z D ≤ 12*ε) (h : 0 ≤ ε) :
    WeightedNear D (67000*ε) (ck x y⁻¹) z⁻¹ ∧
    WeightedNear D (67000*ε) (ck x⁻¹ y) z⁻¹ ∧
    WeightedNear D (67000*ε) (ck x⁻¹ y⁻¹) z := by
  have a := undoNear p.ac.near hx hz
  have b := undoNear p.bc.near hy hz
  refine ⟨?_,?_,?_⟩
  · have t := b.symm.inv.symm
    rw [show (ad y⁻¹ z)⁻¹ = ad y⁻¹ z⁻¹ by unfold ad; group] at t
    rw [show ck x y⁻¹ = ad y⁻¹ (ck x y)⁻¹ by unfold ck ad; group]
    exact ((turnNear p.ab.near.symm.inv.symm y⁻¹).trans t).mono
      (by rw [disp_inv]; linarith only [hy,hz,h])
  · have t := a.symm.inv.symm
    rw [show (ad x⁻¹ z)⁻¹ = ad x⁻¹ z⁻¹ by unfold ad; group] at t
    rw [show ck x⁻¹ y = ad x⁻¹ (ck x y)⁻¹ by unfold ck ad; group]
    exact ((turnNear p.ab.near.symm.inv.symm x⁻¹).trans t).mono
      (by rw [disp_inv]; linarith only [hx,hz,h])
  · rw [show ck x⁻¹ y⁻¹ = ad x⁻¹ (ad y⁻¹ (ck x y)) by unfold ck ad; group]
    exact ((turnNear ((turnNear p.ab.near y⁻¹).trans b) x⁻¹).trans a).mono
      (by rw [disp_inv,disp_inv]; linarith only [hx,hy,h])

open RootSOS RootSOS.Witness
variable (h : Raw B D ε)
include h
/-- Every signed relatorTight in the stored encoding has small right-weighted error. -/
theorem relatorTight (i : Fin 6) (t : ℕ) :
    WeightedNear D (68000*ε) (RootSOS.ev B.shears (RootSOS.law i t)) 1 := by
  have h0 := h.pos
  have a := h.shear_rows i
  obtain ⟨p,q,v⟩ := signTight a (h.moveShears _) (h.moveShears _) (h.moveShears _) h.pos
  have tail {x y : UnitaryMatrix d} {t' : ℝ}
      (u : WeightedNear D t' x y) (hy : disp y D ≤ 12*ε)
      (hu : t' ≤ 67000*ε) : WeightedNear D (68000*ε) (x*y⁻¹) 1 := by
    have w := u.right y⁻¹
    rw [mul_inv_cancel, disp_inv] at w
    exact w.mono (by linarith)
  have ti {x y : UnitaryMatrix d} (u : WeightedNear D (67000*ε) x y⁻¹)
      (hy : disp y D ≤ 12*ε) : WeightedNear D (68000*ε) (x*y) 1 := by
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

theorem insertTight (t : ℕ) : WeightedNear D (68000*ε+456*ε) (ev B.shears (ins t)) 1 := by
  have rotate (w : Word) (k : ℕ) (hw : w.length ≤ 5)
      (a : WeightedNear D (68000*ε) (ev B.shears w) 1) :
      WeightedNear D (68000*ε+456*ε)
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
          WeightedNear D (68000*ε) (ev B.shears (law i j))⁻¹ 1 := by
        have u := (relatorTight h i j).symm.left (ev B.shears (law i j))⁻¹
        rwa [mul_one, inv_mul_cancel] at u
      exact z _ _
  · exact rotate _ _ (law_length _ _) (relatorTight h _ _)

theorem moveOne (w : Word) (t : ℕ) (hw : w.length ≤ 19) :
    WeightedNear D (69000*ε) (ev B.shears (RootSOS.move w t)) (ev B.shears w) := by
  let k := t >>> 10
  have ht := ((insertTight h t).left (ev B.shears (w.take k))).right (ev B.shears (w.drop k))
  rw [mul_one, ← ev_append B.shears (w.take k) (w.drop k), List.take_append_drop] at ht
  unfold RootSOS.move
  dsimp only
  rw [ev_red, ev_append, ev_append]
  exact ht.mono (by
    linarith only [h.pos,h.moved_short (w.drop k) (by rw [List.length_drop]; omega)])

theorem movePath (w : Word) (c n : ℕ) (hw : w.length + 5*n ≤ 19) :
    WeightedNear D (n*(69000*ε)) (ev B.shears (walk w c n)) (ev B.shears w) := by
  induction n generalizing c with
  | zero =>
    rw [walk, Nat.cast_zero, zero_mul]
    exact WeightedNear.refl _ _
  | succ n ih =>
    rw [walk, Nat.cast_succ, add_mul, one_mul, add_comm]
    have hl := (walk_length w (c >>> 13) n).trans (by omega : w.length + 5*n ≤ 19)
    exact (moveOne h _ (c % 8192) hl).trans (ih (c >>> 13) (by omega))

theorem endpointsTight (p : Site) :
    WeightedNear D (207000*ε) (endpoints B.shears p).1 (endpoints B.shears p).2 := by
  have hc : cert.count p.1 p.2 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hl := product_length p.1 p.2
  have ht := movePath h (cert.product p.1 p.2) (cert.path p.1 p.2)
    (cert.count p.1 p.2) (by omega)
  have hu : (cert.count p.1 p.2 : ℝ) ≤ 3 := by exact_mod_cast hc
  exact ht.symm.mono (by
    linarith only [h.pos,mul_le_mul_of_nonneg_right hu (by
      linarith only [h.pos] : 0 ≤ 69000*ε)])

#print axioms endpointsTight
end MIPStar.Connes.Phase3Obstruction
