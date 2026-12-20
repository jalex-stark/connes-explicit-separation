import Connes.GapFormal.QuadAffine

/-! costpower.tex eq:quadratic. Affine graph in the last variable and its complement. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {M F : Type} [Fintype M] [Field F]


/-- Position of the grid, separating its last coordinate (eq:quadratic). -/
abbrev Site (M F : Type) := (M → F) × F

/-- Positions off the inspected graph (eq:quadratic). -/
abbrev Other (M F : Type) [Field F] := (M → F) × Fˣ

/-- Encode a site by adjoining its last coordinate (eq:quadratic). -/
def coords (t : Site M F) : Option M → F
  | none => t.2
  | some i => t.1 i

omit [Fintype M] in
omit [Field F] in
/-- The extended coordinate vector determines the site (eq:quadratic). -/
lemma coords_inj : Function.Injective (coords (M:=M) (F:=F)) := by
  intro x y e
  exact Prod.ext (funext fun i => congrFun e (some i)) (congrFun e none)

/-- List points off the chosen affine graph using a nonzero vertical offset (eq:quadratic). -/
def outside (h : Aff M F) (t : Other M F) : Site M F :=
  (t.1,ev h t.1 + t.2.val)

/-- Each outside point occurs at most once (eq:quadratic). -/
lemma outside_inj (h : Aff M F) : Function.Injective (outside h) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e',k⟩ := Prod.mk.inj e
  dsimp only at e' k
  subst u
  exact Prod.ext rfl (Units.ext (add_left_cancel k))

/-- Affine equation of the graph (eq:quadratic). -/
def plane (h : Aff M F) : Aff (Option M) F :=
  (-h.1,fun i => Option.elim i 1 (fun j => -h.2 j))

/-- The graph equation evaluates to the signed vertical displacement (eq:quadratic). -/
lemma plane_eq (h : Aff M F) (t : Site M F) :
    ev (plane h) (coords t) = t.2-ev h t.1 := by
  simp only [ev,linear,Fintype.sum_option,plane,Option.elim_none,Option.elim_some,coords,
    one_mul,neg_mul,sum_neg_distrib]
  ring

variable [Fintype F] [DecidableEq F] [DecidableEq M]

/-- Inspect the graph and expose its complement by nonzero offsets (eq:quadratic). -/
def inspect (M F : Type) [Fintype M] [DecidableEq M] [Field F] [Fintype F] [DecidableEq F] :
    Screen (Aff M F) (Site M F) (M → F) (Other M F) (Fintype.card F) :=
  graph_law.screen outside outside_inj

/-- Count all outside positions (eq:quadratic). -/
theorem outside_count : Fintype.card (Other M F) =
    Fintype.card F ^ Fintype.card M * (Fintype.card F - 1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_units]

#print axioms inspect
#print axioms plane_eq
#print axioms outside_count
end MIPStar.GapFormal.Power
