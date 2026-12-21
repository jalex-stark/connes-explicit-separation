import Deprecated.Connes.Phase3Small.DriftBlend

namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort Phase3Weft
noncomputable section
variable {n m l t : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}

theorem restores (h : s.Valid w (u.board c)) (ready : Tide.Ready (w:=w) r s u c)
    (valid : u.Valid c) (paid : Coast.Paid (w:=w) r s (u.board c) 600000)
    (chk : Checked (w:=w) r s (u.board c)) :
    Tide.Restores (w:=w) r (s.board (u.board c)) c 174000 := by
  intro d k T δ D ht
  let q := Coast.trial D h paid
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (balanced valid q ht)
  have pos := D.nonneg
  refine ⟨d',k',Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y hxy a b mask _ good
  rw [show 174000*δ/2 = 87000*δ by ring]
  apply Square.restricted _ (by positivity) a b mask good
  have z := price D h ready valid paid chk (u.restore x) y (by rw [valid.covers]; exact hxy)
  rw [valid.covers] at z
  apply le_trans _ z
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  split
  · rfl
  · exact (hr x y i j).trans (balanced_corr valid q ht x y i j)

#print axioms restores
end
end MIPStar.Connes.Phase3Small.Drift
