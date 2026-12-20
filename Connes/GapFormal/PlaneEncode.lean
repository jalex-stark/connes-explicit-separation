import Connes.GapFormal.PlaneRecord

/-! costprofile.tex. Inject the pair of arrays into the compressed record. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

variable {P J G : F[X][Y]}

variable [Fintype F] {r : F → F[X]}

/-- Pair of rectangular coefficient arrays for the counting argument (prop:collision). -/
abbrev Domain (F : Type) [Fintype F] (n m d : ℕ) :=
  Table F (n+d) (Fintype.card F-m) × Table F n (Fintype.card F-(m+d))

/-- Map the packed polynomial pair to its compressed record (prop:collision). -/
def encode (G : F[X][Y]) (r : F → F[X]) (n m d : ℕ)
    (x : Domain F n m d) : Record G n d :=
  record G r n d (block x.1) (block x.2)

/-- The compressed data determine both coefficient arrays (prop:collision). -/
theorem encode_inj (p : P ≠ 0) (c : IsRelPrime P J) (k : Agrees (G*P) (G*J) r)
    (hr : Bounds d r) (i : 0 < width P J d) (j : height P J d + d < Fintype.card F) :
    Function.Injective (encode G r (width P J d) (height P J d) d) := by
  intro v w h
  have vx := block_x v.1 (by omega)
  have wx := block_x w.1 (by omega)
  have vy := block_x v.2 i
  have wy := block_x w.2 i
  have e := same_record k hr vx vy wx wy h
  have a := (dy_sub _ _).trans_lt (max_lt (block_y v.1 (by omega)) (block_y w.1 (by omega)))
  have b := (dy_sub _ _).trans_lt (max_lt (block_y v.2 (by omega)) (block_y w.2 (by omega)))
  have z : (block v.1-block w.1)*P + (block v.2-block w.2)*J = 0 := by
    refine rows_zero univ _ ?_ (fun y _ => e y)
    rw [card_univ]
    exact height_product (d:=d) (by omega) (by omega)
  have u := kernel p c ((dx_sub _ _).trans_lt (max_lt vx wx))
    ((dx_sub _ _).trans_lt (max_lt vy wy)) z
  exact Prod.ext (block_inj (sub_eq_zero.mp u.1)) (block_inj (sub_eq_zero.mp u.2))

#print axioms encode_inj
end MIPStar.GapFormal.ScalePrice.Plane
