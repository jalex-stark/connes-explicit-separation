import Connes.MuxNaimark
import Connes.Dilate.Rect
import Connes.MuxReindex

/-! MUX §1, generalized from Dilate, from arbitrary trusted quantum strategies to exact
rectangular models. Every correlation entry, including zero entries, is preserved.
Neither the strategy nor the state is required to be synchronous or tracial. -/
namespace MIPStar.Connes.Mux

open Matrix AltPort
open Dilate (rect rect_normalized rect_probability)
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
variable {A B ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Squaring a single projected inclusion gives the original effect. -/
theorem gram {P : α → Matrix (Amp α ι) (Amp α ι) ℂ} (hP : Family P) (a : α) :
    (P a * J α ι)ᴴ * (P a * J α ι) = (J α ι)ᴴ * P a * J α ι := by
  rw [conjTranspose_mul,hP.adj,Matrix.mul_assoc,← Matrix.mul_assoc (P a),hP.idem,
    Matrix.mul_assoc]

end
end MIPStar.Connes.Mux
