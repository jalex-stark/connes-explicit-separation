import Connes.Phase3Small.Paths

/-! Carry the ordered pair of readable bits to the representatives.
Only two projections at a single site are multiplied as commuting
operators. The product on the other side is kept in a fixed order. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Duo (Site)
open Double (Test Letter bitA bitB cut join)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

/-- Report a class of inner digits and forget the payload. -/
def report (v : Meter Letter d) (f : I → Label) := (v.post Prod.fst).post f

theorem splitA (u : Site) (v : Meter Letter d) (a : I) :
    (report v (p.left u)).P (p.left u a) =
      (cut v (bitA (p.a u).1)).P (bitA (p.a u).1 a) *
      (cut v (bitA (p.a u).2)).P (bitA (p.a u).2 a) := by
  rw [cut,cut,Nine.both]
  rfl

theorem splitB (u : Site) (v : Meter Letter d) (a : I) :
    (report v (p.right u)).P (p.right u a) =
      (cut v (bitB (p.w.col u) (p.b u).1)).P (bitB (p.w.col u) (p.b u).1 a) *
      (cut v (bitB (p.w.col u) (p.b u).2)).P (bitB (p.w.col u) (p.b u).2 a) := by
  rw [cut,cut,Nine.both]
  rfl

namespace Middle
variable (s : Middle p c T δ) (r : p.Centers)

end Middle
end
end MIPStar.Connes.Phase3Small
