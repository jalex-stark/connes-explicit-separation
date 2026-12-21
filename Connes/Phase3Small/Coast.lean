import Connes.Phase3Small.GrainLinks

/-! Transport a site report to its center. A representative needs no
movement. Otherwise charge each of the two retained sign axes according
to the center path that the axis actually uses. -/
namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Duo (Site)
open Double (Test bitA bitB cut)
open SwitchRow (row)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

def central (i j : J) := Grain.table (row i) j
def left (p : Frame) (u : Site) := 528 + central (p.w.row u) (p.a u).1 + central (p.w.row u) (p.a u).2
def right (p : Frame) (v : Site) := 528 + central (p.b v).1 (p.w.col v) + central (p.b v).2 (p.w.col v)

variable {s : Aligned p c T (88*δ)} (q : Grain.Profile s) (hd : 0 ≤ δ) (r : p.Centers) (f : Grain.Fits r)
include q hd f

end
end MIPStar.Connes.Phase3Small.Coast
