import Connes.GapFormal.LocalLines

/-! Dinur/paper/costpacked.tex, costtranscript.tex. Supply the true
partial polynomials and all deterministic prediction rules to the
visible-pair game (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]

namespace Source

section
variable (g : Source X Y I J F) (s : Fin 18 ↪ F) (E : Fin 15 ↪ F) (p : Cell ↪ Grid)
    (m : Weight → Rows F →ₗ[F] F)
    (hm : HS.Collision (Draw.uniform Weight) (fun i v => m i v) (2/262144))
    (b : Bundle F) (r : Index → Report F → Nine)

/-- Apply the chosen weight functional to the rows of the selected side. -/
def weighted (i : Pair X Y) (v : Record F) : F :=
  if i.1 then m i.2.2.2 (g.B i.2.1 i.2.2.1 v)
  else m i.2.2.2 (g.A i.2.1 i.2.2.1 v)

/-- Linear weighting preserves the cubic row restriction. -/
theorem cubic (i : Pair X Y) : Cubic (g.weighted m i) := by
  rcases i with ⟨o,x,y,k⟩
  cases o
  · exact Cubic.linear (u:=g.A x y) (g.ca x y) (m k)
  · exact Cubic.linear (u:=g.B x y) (g.cb x y) (m k)

/-- Choose cellwise cubic coefficients for the weighted discrepancy. -/
def coefficients (i : Pair X Y) := (g.cubic m i).choose

/-- Instantiate the wire protocol with the weighted cubics and report hashes. -/
def gamePlan : Protocol X Y F where
  lines := (b.geometry s).lines
  batches := (b.geometry s).batches
  atSlot := (b.geometry s).atSlot
  scalar := (b.geometry s).scalar
  compress := (b.geometry s).compress
  last i := integrand E p (g.coefficients m i)
  total := checksum E
  eval := evalAt (n:=56)
  hash := r

/-- Supply the line readings, partial sums and prefix reports for a legal label. -/
def book : (g.gamePlan s E p m b r).Book (g.addresses s E p m hm) where
  reading := reading s
  word := answer
  honest := accurate s
  sums i z j l := sumAt E p (g.coefficients m i) (reading s l) z j
  reports i j u l := report E p (g.coefficients m i) (bound s l) j u
  first i z := by
    funext l
    refine (SumTest.first (f:=reading s l) E p (g.coefficients m i) z).trans
      (((g.cubic m i).choose_spec (record s E p l)).trans ?_)
    rcases i with ⟨o,x,y,k⟩
    cases o <;> rfl
  last i z l := by
    dsimp only [gamePlan]
    exact SumTest.last (f:=reading s l) E p (g.coefficients m i) z
  before i z j l := by
    dsimp only [gamePlan]
    exact pre E p (g.coefficients m i) (bound s l) z j
  after i z j l := by
    dsimp only [gamePlan]
    exact post E p (g.coefficients m i) (bound s l) z j

/-- Local label recovery supplies the protocol's decoder condition at every address. -/
theorem recover (h : b.Recovers s) :
    ∀ i, (g.gamePlan s E p m b r).geometry.Decodes
      ((g.addresses s E p m hm).anchors.ok i) (g.book s E p m hm b r).reading := by
  rintro (x|y) <;> exact h

end

/-! Dinur/paper/costscaleprice.tex. Reduce the final theorem to
the independent-address game with cubic records, the information
set and the two local operator estimates. -/
variable [Nonempty X] [CharP F 2] (g : Source X Y I J F) (s : Fin 18 ↪ F)
    (E : Fin 15 ↪ F) (p : Cell ↪ Grid) (b : Bundle F)

include g
/-- sec:scaleprice. Choose the prefix weights and hashes, then use the two incidence
comparisons. -/
theorem finish_trial (n : Sizes X Y F) (cp : Capacity s E p) (h : b.Recovers s) :
    HasTrial := by
  obtain ⟨m,hm⟩ := Lists.weights F n.field
  obtain ⟨r,hr⟩ := Lists.hashes F n.field
  obtain ⟨Z,D,hD,S,q,l,hq⟩ := g.complete s E p m hm cp
  let e := g.gamePlan s E p m b r
  let d := g.addresses s E p m hm
  let v := g.book s E p m hm b r
  exact e.result_trial d v n (g.rational s E p m hm)
    (b.rationalLines s) (b.rationalBatch s)
    (Curve.P (chart s) e n.field rfl)
    (Curve.J b.slots b.law (chart s) e n.field rfl rfl rfl)
    (report_collision n.field) hr S q l hq
    (e.recovers d v (g.recover s E p m hm b r h))

end Source
end MIPStar.GapFormal.ScalePrice.Codes
