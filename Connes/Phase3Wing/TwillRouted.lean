import Connes.Phase3Wing.Block
import Connes.Phase3Wing.TwillLayer
import Connes.Tradeoff.SingleWing

/-! Use the rectangular raw-amplitude obstruction directly after the
single-square transport in Phase3Gap.Wing. -/
namespace MIPStar.Connes.Phase3Wing.Twill.Route
open Phase3Gap
open Square Matrix AltPort Finset Mux Crown Tradeoff.SingleRect
noncomputable section
variable {QA QB h w d k : ℕ} {T : Rect d k} {δ : ℝ}
  {p : Plan QA QB h w} {s : Pack.Layout h w}

def grid (v : p.Valid s) : Grid (Fin QA) (Fin QB) :=
  ⟨p.rA,p.cB,p.repA,p.repB,v.repA_ok,v.repB_ok⟩

end
end MIPStar.Connes.Phase3Wing.Twill.Route
