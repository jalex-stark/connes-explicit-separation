import Connes.GapFormal.SamplerCenter

/-! Dinur/paper/costdirect.tex, a full transcript measured against
the successful decoder in either placement. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

/-- Truth comes from a fixed decoder label, tell from the full answer. Both can depend on all the
challenge data (sec:direct). -/
structure Claims (d : Anchors A T L F) (D R : Type) where
  tell : T → R → Fin 19 → D → F
  truth : T → R → Fin 19 → L → F
  first : ∀ i r, truth i r 0 = d.start i



namespace Sampler
variable (a : Sampler d X R)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)

open Real
variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)

variable [Fintype F] [DecidableEq F] (c : Claims d D R)

/-- Full player on the left (sec:direct). -/
def trackL (i : T) (r : R) : PathMass 18 :=
  PathMass.measured (d.ok (d.addr i)) (c.tell i r) (c.truth i r)
    (S.P (a.full i r)).toProjectors (HS.flipped (Q (d.addr i)))
    (HS.rect (S.u (a.full i r)))

/-- Full player on the right (sec:direct). -/
def trackR (i : T) (r : R) : PathMass 18 :=
  PathMass.measured (d.ok (d.addr i)) (c.tell i r) (c.truth i r)
    (S.Q (a.full i r)).toProjectors (HS.flipped (P (d.addr i)))
    (HS.rect (S.v (a.full i r)))ᵀ

/-- Path masses averaged over the transcript and both physical orientations (sec:direct). -/
def paths := PathMass.average a.tape fun z =>
  PathMass.average coin fun o => if o then a.trackR S P c z.1 z.2 else a.trackL S Q c z.1 z.2

omit [Fintype F] in
/-- Each claim error averages the two oriented errors (sec:direct). -/
lemma path_bad (i : Fin 19) :
    (a.paths S P Q c).bad i =
      (a.tape.E (fun z => (a.trackL S Q c z.1 z.2).bad i)+
       a.tape.E (fun z => (a.trackR S P c z.1 z.2).bad i))/2 := by
  simp only [paths,PathMass.average,coin_E,Bool.false_eq_true,if_false,if_true,
    div_eq_mul_inv,Draw.scale',Draw.add]

omit [Fintype F] in
/-- Each correction mass averages the two oriented corrections (sec:direct). -/
lemma path_edge (j : Fin 18) :
    (a.paths S P Q c).edge j =
      (a.tape.E (fun z => (a.trackL S Q c z.1 z.2).edge j)+
       a.tape.E (fun z => (a.trackR S P c z.1 z.2).edge j))/2 := by
  simp only [paths,PathMass.average,coin_E,Bool.false_eq_true,if_false,if_true,
    div_eq_mul_inv,Draw.scale',Draw.add]

end Sampler
#print axioms Sampler.path_bad
#print axioms Sampler.path_edge
end MIPStar.GapFormal.ScalePrice
