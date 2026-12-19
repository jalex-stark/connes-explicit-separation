import Connes.Phase3Small.CanopyGame

namespace MIPStar.Connes.Phase3Small.Canopy
open Square Matrix Finset Weft Phase3Weft
open Harbor (Rates alice bob)
open Fern (Seed)
noncomputable section
variable {n m l t h k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
  {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
  {T : Rect h k} {δ : ℝ} {d : Design l m t} {Z : Fin t → Seed m t} {L : ℕ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
  (ready : Ready (w:=w) τ r s u c d Z L) (valid : u.Valid c)

theorem reverse (P R : Obs h) (i j : J)
    (h : size (comm P R i j T)^2 ≤ (240000*δ)^2) :
    size (comm R P j i T)^2 ≤ (240000*δ)^2 := by
  rw [← size_neg]
  simpa only [Phase3Weft.comm,Phase3Weft.delta,neg_sub] using h

include ready valid
set_option maxHeartbeats 1900000 in
theorem driven (z : Fin 4) (x : Fin l ⊕ Fin t) (witness : u.restore (u.source x) = x)
    (V : I → I → Bool) (v : Sprig.Test V (d.job z).axis)
    (e : Driven (w:=w) τ r s u d Z (d.job z) x) :
    let j := d.job z
    (∑ a, ∑ b, if V a b then 0 else entry u (seen D d) x a T
      (Sprig.read (Tide.plain (D.b j.sample)) (bob D j.replacement) j.active b)) ≤ (580000*δ)^2 := by
  dsimp only
  have g := Bud.pass D (ready.2.2.2.1 z)
  cases x with
  | inl q =>
    change q = (d.job z).witness at e
    refine le_trans (Bud.basic (δ:=δ) (seen D d) q (d.job z).axis V v ?_) ?_
    · simp only [seen,ready.2.1 q witness]
      rw [e]
      exact g
    · linarith only [sq_nonneg δ]
  | inr i =>
    obtain ⟨a,b,p⟩ := e
    have row := ready.2.2.1 i
    simp only [Row,a] at row
    have r₀ := cheap D i row
    have j : (Loft.charge (w:=w) τ r (via s d i) u i (Fern.prices Z i):ℝ) ≤ (240000*2000)^2 :=
      by exact_mod_cast b
    have h := r₀.trans (show _ ≤ (240000*δ)^2 by
      linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg δ)])
    have k := (valid.rows i).2.1
    change (∑ a, ∑ b, if V a b then 0 else
      blend (readBit (seen D d) (u.moved i).first a) (readBit (seen D d) (u.moved i).last a) T
        (Sprig.read (Tide.plain (D.b (d.job z).sample)) (bob D (d.job z).replacement)
          (d.job z).active b)) ≤ (580000*δ)^2
    simp only [readBit,seen,row.1,row.2.1]
    have t (f : Face l) (m : Meets (d.job z) f) : Sprig.Test V f.axis ∧
        Bud.Signal (alice D f.index) f.axis (Tide.plain (D.b (d.job z).sample))
          (bob D (d.job z).replacement) (d.job z).active T δ := by
      rw [m.1,m.2]
      exact ⟨v,g⟩
    rcases p with e|e
    · exact Bud.paired _ _ _ _ V k (t _ e).1 (t _ e).2 h
    · have q := Bud.paired _ _ _ _ V k.symm (t _ e).1 (t _ e).2
        (reverse (alice D (u.moved i).first.index) (alice D (u.moved i).last.index)
          (u.moved i).first.axis (u.moved i).last.axis h)
      refine le_trans (le_of_eq ?_) q
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [blend_comm]

#print axioms driven
end
end MIPStar.Connes.Phase3Small.Canopy
