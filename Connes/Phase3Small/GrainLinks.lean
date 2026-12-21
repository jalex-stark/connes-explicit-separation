import Connes.Phase3Small.GrainCost
import Connes.Phase3Small.SwitchRow

namespace MIPStar.Connes.Phase3Small.Grain
open Square Matrix Orbit
open Duo (Site)
open Double (Test bitA bitB cut)
open Nine (twice read_pull)
open SwitchRow (row)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}

def Profile (s : Aligned w c T (88*δ)) : Prop :=
  ∀ (u v : Site), w.link u v → ∀ b : Bool,
    Square.Close ((units u v : ℝ)*δ) ((cut (s.p u) (bitA (w.w.col v))).P b*T)
      (T*(cut (s.q v) (bitB (w.w.col v) (w.w.row u))).P b)

def table (i j : J) := ![![33,33,33],![88,198,88],![66,220,66]] i j

def uses (w : Frame) (u v a z : Site) (n : ℕ) :=
  (w.link u v ∧ units u v ≤ n) ∨
  (w.bridge u v a z ∧ units u z + units a z + units a v ≤ n)

def Fits (r : w.Centers) : Prop :=
  ∀ i j : J, uses w (r.x (row i)) (r.y j) (if i=1 then (1,3) else (2,0))
    (if i=1 then (2,0) else (1,0)) (table i j)

variable {s : Aligned w c T (88*δ)} (h : Profile s) (hd : 0 ≤ δ)
include h hd

end
end MIPStar.Connes.Phase3Small.Grain
