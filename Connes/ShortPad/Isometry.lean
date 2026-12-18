module

public import Connes.ShortPad.Support

@[expose] public section
/-! Add one copy of the missing initial space to each connecting
partial isometry. This construction does not alter its compression. -/
/- Adapted locally from Padding.Isometry for the shorter high classes. -/
namespace MIPStar.Connes.ShortPad

open Padding (size size_pos Column Big slot gram full away L basic lift pull push crop pull_lift
  lift_mul lift_star lift_proj small lift_norm pull_norm original lift_trace lift_hs cross split pull_error)
open Bands (mass subtract)
open Matrix ThomGame.Analysis ShortBand
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor) (i : t.S)

def missing := a.src i - star (a.x i) * a.x i

theorem initial : star (a.x i)*a.x i * a.src i = star (a.x i)*a.x i :=
  (IsStarProjection.le_iff_mul_eq_left (a.link i).source (a.source i)).mp (a.link i).initial

theorem missing_proj : IsStarProjection (missing a i) :=
  (a.link i).source.sub_of_mul_eq_left (a.source i) (initial a i)

theorem missing_support : missing a i * a.src i = missing a i := by
  rw [missing,Matrix.sub_mul,(a.source i).isIdempotentElem.eq,initial]

def column : Column m t.S := base t * a.x i + spare i * missing a i
def iso : Big m t.S := column a i * (base t)ᴴ

theorem crop_column : (base t)ᴴ * column a i = a.x i := by
  rw [column,Matrix.mul_add,← Matrix.mul_assoc,basic,Matrix.one_mul,← Matrix.mul_assoc,
    orth₁,Matrix.zero_mul,add_zero]

theorem spare_column : (spare i)ᴴ * column a i = missing a i := by
  rw [column,Matrix.mul_add,← Matrix.mul_assoc,orth₂,Matrix.zero_mul,← Matrix.mul_assoc,
    spare_full,Matrix.one_mul,zero_add]

theorem gram_column : (column a i)ᴴ * column a i = a.src i := by
  conv_lhs => lhs; rw [column]
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,Matrix.add_mul,
    Matrix.mul_assoc,crop_column,Matrix.mul_assoc,spare_column,
    ← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,
    (missing_proj a i).isSelfAdjoint.star_eq,(missing_proj a i).isIdempotentElem.eq,
    missing,add_comm,sub_add_cancel]

theorem room_column : room t i * column a i = column a i := by
  rw [column,Matrix.mul_add,← Matrix.mul_assoc,room_base,
    Matrix.mul_assoc (base t),(a.link i).left,← Matrix.mul_assoc,room_spare]

theorem src_column : column a i * a.src i = column a i := by
  rw [column,Matrix.add_mul,Matrix.mul_assoc,(a.link i).right,
    Matrix.mul_assoc,missing_support]

theorem iso_gram : star (iso a i)*iso a i = lift (a.src i) := by
  rw [iso,Matrix.star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (base t) _ (column a i),gram_column]
  rfl

theorem room_iso : room t i * iso a i = iso a i := by
  rw [iso,← Matrix.mul_assoc,room_column]

theorem src_iso : iso a i * lift (a.src i) = iso a i := by
  change column a i * (base t)ᴴ * (base t * a.src i * (base t)ᴴ) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (base t),
    basic,Matrix.mul_one,src_column]
  rfl

end
end MIPStar.Connes.ShortPad
