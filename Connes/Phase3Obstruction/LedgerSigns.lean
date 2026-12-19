import Connes.Phase3Obstruction.LedgerShear

/-! Reuse the signed word argument in FareSigns for the shear-only hypothesis. -/
namespace MIPStar.Connes.Phase3Obstruction.Ledger
open Crown AltPort FiveSharp Weighted Accel ConnesSeven
open Fare (signTight)
set_option maxHeartbeats 600000
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d}
open RootSOS RootSOS.Witness
variable (h : Shear B D ε)
include h

theorem relatorTight (i : Fin 6) (t : ℕ) :
    WeightedNear D (3500*unsignedCost t*ε) (RootSOS.ev B.shears (RootSOS.law i t)) 1 := by
  have h0 := h.pos
  have a := rowsSmall h i
  obtain ⟨p,q,v⟩ := Fare.signTight a (h.moveShears _) (h.moveShears _) (h.moveShears _) h.pos
  have tail {x y : UnitaryMatrix d} {a b : ℝ}
      (u : WeightedNear D (a*ε) x y) (hy : disp y D ≤ 12*ε)
      (hu : a+24 ≤ b) : WeightedNear D (b*ε) (x*y⁻¹) 1 := by
    have w := u.right y⁻¹
    rw [mul_inv_cancel, disp_inv] at w
    exact w.mono (by linarith only [hy,mul_le_mul_of_nonneg_right hu h0])
  have ti {x y : UnitaryMatrix d} {b : ℝ} (u : WeightedNear D (6970*ε) x y⁻¹)
      (hy : disp y D ≤ 12*ε) (hu : 6994 ≤ b) : WeightedNear D (b*ε) (x*y) 1 := by
    have w := u.right y
    rw [inv_mul_cancel] at w
    exact w.mono (by linarith only [hy,mul_le_mul_of_nonneg_right hu h0])
  have eqc (x y : UnitaryMatrix d) : RootSOS.comm x y = ck x y := (formula x y).symm
  have cases : ∃ k, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = k + 5 :=
    ⟨t - 5, by omega⟩
  rcases cases with ⟨k,rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    simp only [RootSOS.law,unsignedCost,Nat.cast_one,Nat.cast_ofNat,RootSOS.ev_append, RootSOS.ev_wc, RootSOS.ev_single,
    RootSOS.letter_flip, RootSOS.letter_pos, eqc]
  · exact a.ac.near.mono (by linarith)
  · exact a.bc.near.mono (by linarith)
  · exact tail a.ab.near (h.moveShears _) (by norm_num)
  · exact ti p (h.moveShears _) (by norm_num)
  · exact ti q (h.moveShears _) (by norm_num)
  · exact tail v (h.moveShears _) (by norm_num)

theorem insertTight (t : ℕ) : WeightedNear D (3500*stepCost unsignedCost t*ε+456*ε) (ev B.shears (ins t)) 1 := by
  have rotate (w : Word) (k : ℕ) (hw : w.length ≤ 5)
      (a : WeightedNear D (3500*stepCost unsignedCost t*ε) (ev B.shears w) 1) :
      WeightedNear D (3500*stepCost unsignedCost t*ε+456*ε)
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
          WeightedNear D (3500*unsignedCost j*ε) (ev B.shears (law i j))⁻¹ 1 := by
        have u := (relatorTight h i j).symm.left (ev B.shears (law i j))⁻¹
        rwa [mul_one, inv_mul_cancel] at u
      exact z _ _
  · exact rotate _ _ (law_length _ _) (relatorTight h _ _)

theorem moveOne (w : Word) (t : ℕ) (hw : w.length ≤ 19) :
    WeightedNear D (((3500*stepCost unsignedCost t+1000):ℝ)*ε) (ev B.shears (RootSOS.move w t)) (ev B.shears w) := by
  let k := t >>> 10
  have ht := ((insertTight h t).left (ev B.shears (w.take k))).right (ev B.shears (w.drop k))
  rw [mul_one, ← ev_append B.shears (w.take k) (w.drop k), List.take_append_drop] at ht
  unfold RootSOS.move
  dsimp only
  rw [ev_red, ev_append, ev_append]
  exact ht.mono (by
    linarith only [h.pos,h.moved_short (w.drop k) (by rw [List.length_drop]; omega)])

theorem movePath (w : Word) (c n : ℕ) (hw : w.length + 5*n ≤ 19) :
    WeightedNear D ((Fare.fee c n:ℝ)*ε) (ev B.shears (walk w c n)) (ev B.shears w) := by
  induction n generalizing c with
  | zero =>
    norm_num [walk,Fare.fee,RootSOS.fare]
    exact WeightedNear.refl _ _
  | succ n ih =>
    rw [walk,show (Fare.fee c (n+1):ℝ)*ε =
          ((3500*stepCost unsignedCost (c%8192)+1000):ℝ)*ε + (Fare.fee (c >>> 13) n:ℝ)*ε by
            rw [Fare.fee,Fare.fee,RootSOS.fare];push_cast;ring]
    have hl := (walk_length w (c >>> 13) n).trans (by omega : w.length + 5*n ≤ 19)
    exact (moveOne h _ (c % 8192) hl).trans (ih (c >>> 13) (by omega))

theorem endpointsTight (p : Site) :
    WeightedNear D ((Fare.fee (cert.path p.1 p.2) (cert.count p.1 p.2):ℝ)*ε) (endpoints B.shears p).1 (endpoints B.shears p).2 := by
  have hc : cert.count p.1 p.2 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hl := product_length p.1 p.2
  have ht := movePath h (cert.product p.1 p.2) (cert.path p.1 p.2)
    (cert.count p.1 p.2) (by omega)
  exact ht.symm

#print axioms endpointsTight
end MIPStar.Connes.Phase3Obstruction.Ledger
