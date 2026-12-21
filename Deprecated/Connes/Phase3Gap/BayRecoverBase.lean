import Deprecated.Connes.Phase3Small.SweepPrice
import Deprecated.Connes.Phase3Gap.BayMotionBase
import Deprecated.Connes.Phase3Gap.BranchCodec
import Deprecated.Connes.Phase3Gap.BranchBits
import Deprecated.Connes.Phase3Small.FletchBase

/-! Reconstruct the full row by measuring its first sign, then the
representative of the omitted sign. Dilate the resulting measurements
only after bounding every losing event. -/
namespace MIPStar.Connes.Phase3Gap.Bay
open Square Matrix AltPort Weft
open Win (sign)
noncomputable section
variable {n m d k : ℕ} {T : Rect d k} {ε : ℝ}
  {c : Play n m} {s : Code n m} {x : Fin n} {z : Rule n m}
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def observe (s : Code n m) (P : Fin n → Obs d) (x : Fin n) (a : I) :=
  match s x with
  | none => (P x).P a
  | some z => part (P z.row) z.bit (sign a z.snd) * part (P x) z.fst (sign a z.fst)

theorem complete (g : valid c s) (P : Fin n → Obs d) (x : Fin n) :
    ∑ a, (observe s P x a)ᴴ * observe s P x a = 1 := by
  cases e : s x with
  | none => simp only [observe,e,(P x).ok.adj,(P x).ok.idem,(P x).ok.total]
  | some z =>
    simp only [observe,e]
    have h := (fit c s g e).1
    let f : Bool × Bool → M d := fun r =>
      (part (P z.row) z.bit r.2 * part (P x) z.fst r.1)ᴴ *
        (part (P z.row) z.bit r.2 * part (P x) z.fst r.1)
    change ∑ a : I, f (twoBits h a) = 1
    rw [(twoBits h).sum_comp f,Fintype.sum_prod_type,← part_sum (P x) z.fst]
    apply Finset.sum_congr rfl
    intro v _
    have A : (part (P x) z.fst v)ᴴ = part (P x) z.fst v := (part_proj _ _ _).2
    have B (w : Bool) : (part (P z.row) z.bit w)ᴴ * part (P z.row) z.bit w =
        part (P z.row) z.bit w := by
      rw [show (part (P z.row) z.bit w)ᴴ = part (P z.row) z.bit w from (part_proj _ _ _).2]
      exact (part_proj _ _ _).1
    dsimp only [f]
    simp_rw [conjTranspose_mul,A,← Matrix.mul_assoc,
      Matrix.mul_assoc (part (P x) z.fst v) (part (P z.row) z.bit _)ᴴ (part (P z.row) z.bit _),B]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,part_sum,Matrix.mul_one]
    exact (part_proj _ _ _).1

def strategy (g : valid c s) (u : Weft.Trial (play c s) T ε) (ht : size T = 1) :
    QStrategy (Fin n) (Fin m) I I (Fin d) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := Trit.normalized ht
  alice x := measurement _ (complete g u.P x)
  bob y := measurement _ (transpose_sum (u.Q y))

end
end MIPStar.Connes.Phase3Gap.Bay
