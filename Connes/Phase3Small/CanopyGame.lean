import Connes.Phase3Small.Canopy

namespace MIPStar.Connes.Phase3Small.Canopy
open Square Matrix Finset Weft Phase3Weft
open Harbor (Rates alice bob)
open Fern (Seed)
noncomputable section
variable {n m l t h k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
  {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
  {T : Rect h k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
  (d : Design l m t)

def seen (x : Fin l) : Obs h :=
  match d.spare x with
  | none => alice D x
  | some z => Mast.asObs (Mast.pin D (d.mast z)) (d.mast z).aux

def box (y : Fin m) : I → M k :=
  if d.inverted y then
    Bloom.read (bob D (Fin.castAdd t y)) (bob D (d.invert y).replacement) true
  else match d.special y with
  | none => (bob D (Fin.castAdd t y)).P
  | some z =>
    let j := d.job z
    Sprig.read (Tide.plain (D.b j.sample)) (bob D j.replacement) j.active

theorem total (y : Fin m) : ∑ b, (box D d y b)ᵀᴴ * (box D d y b)ᵀ = 1 := by
  unfold box
  split
  · exact Bloom.full _ _ _
  cases d.special y
  · exact transpose_sum _
  · exact Sprig.full _ _ _

def game (g : u.Valid c) (ht : size T = 1) :
    QStrategy (Fin n) (Fin m) I I (Fin h) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := Trit.normalized ht
  alice x := average (measurement _ (operator_sum g (seen D d) (u.restore x)))
    (measurement _ (flipped_sum g (seen D d) (u.restore x)))
  bob y := measurement _ (total D d y)

theorem corr (g : u.Valid c) (ht : size T = 1) (x : Fin n) (y : Fin m) (a b : I) :
    (game D d g ht).corr x y a b =
      entry u (seen D d) (u.restore x) a T (box D d y b) :=
  half_probability _ _ _ _

/-- An external price for each row using a synthesized sign. -/
def Drives (L : ℕ) : Prop :=
  ∀ (a : Mast.Aim l m t), Mast.Tests (w:=w) τ r s u c a → Mast.Format u c a →
  ∀ (P : Fin l → Obs h), P a.main = alice D a.main → P a.spare = Mast.asObs (Mast.pin D a) a.aux →
  ∀ y ∈ c.choices (u.moved a.row).old, loss P (u.moved a.row).first (u.moved a.row).last T
    (bob D (Fin.castAdd t y)) (c.check (u.moved a.row).old y) ≤ ((L:ℝ)*δ)^2

theorem high : Drives D 1000000 := by
  intro a g f P e z y r
  simpa only [Nat.cast_ofNat] using Mast.special D a g f P e z y r

variable {d} {Z : Fin t → Seed m t}
theorem cheap (i : Fin t) (e : Ordinary (w:=w) τ r s u c d Z i) :
    let f := (u.moved i).first
    let g := (u.moved i).last
    size (comm (alice D f.index) (alice D g.index) f.axis g.axis T)^2 ≤
      (Loft.charge (w:=w) τ r (via s d i) u i (Fern.prices Z i) : ℝ)/2000^2*δ^2 := by
  obtain ⟨_,_,v⟩ := e
  split at v
  · exact Leaf.comm_price (s:=via s d i) D _ _ _ v
  · exact Fern.comm_price (s:=via s d i) D _ _ v

#print axioms corr
#print axioms high
#print axioms cheap
end
end MIPStar.Connes.Phase3Small.Canopy
