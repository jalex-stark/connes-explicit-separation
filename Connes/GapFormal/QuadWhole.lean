import Connes.GapFormal.QuadRefill

/-! costpacked.tex sec:packed. Pairwise independence across all positions before inspection. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {M F : Type} [Fintype M] [Field F]

variable {C X : Type} [AddCommGroup C] [Fintype C] [Fintype X] [Nonempty X]
  (d : Projection F C X)
variable [Fintype F] [DecidableEq F] [DecidableEq M]


/-- Add an affine perturbation with no quadratic coefficients (sec:packed). -/
def addLinear (l : Aff (Option M) F) : Address M F C :=
  (d.π l.1,l.2,0)

omit [DecidableEq F] [Fintype F] [DecidableEq M] in
/-- Compute the resulting change of the projected word (sec:packed). -/
lemma plus (i : Address M F C) (l : Aff (Option M) F) (t : Site M F) :
    word d (i+addLinear d l) t =
      d.name (raw d i t + d.π (ev l (coords t))) := by
  simp only [word,raw,Prod.fst_add,Prod.snd_add,addLinear,tail_add,map_add]
  simp only [tail,ev,linear,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,map_add]
  congr 1
  abel

omit [DecidableEq F] in
/-- Affine perturbations give pairwise uniform letters at every pair of sites (sec:packed). -/
lemma linearLaw (i : Address M F C) :
    Letters (Draw.uniform (Aff (Option M) F)) (fun t l => word d (i+addLinear d l) t) := by
  simp only [plus]
  refine (graph_law.reindex coords coords_inj).project
    (fun t a => d.name (raw d i t + d.π a)) ?_
  intro t f
  simpa only [one_mul] using d.affine (raw d i t) one_ne_zero f

omit [DecidableEq F] in
/-- The uniform address itself gives pairwise independent uniform letters (sec:packed). -/
theorem allLetters :
    Letters (Draw.uniform (Address M F C)) (fun t i => word d i t) := by
  have rand (f : Address M F C → ℝ) :
      (Draw.uniform (Address M F C)).E f =
        (Draw.uniform (Address M F C)).E fun i =>
          (Draw.uniform (Aff (Option M) F)).E fun l => f (i+addLinear d l) := by
    rw [Draw.flip]
    refine Eq.symm ((Draw.cong _ (g := fun _ => (Draw.uniform (Address M F C)).E f)
      ?_).trans (Draw.const ..))
    exact fun l => uniform_equiv (Equiv.addRight (addLinear d l)) f
  constructor
  · intro t f
    rw [rand]
    exact (Draw.cong _ (fun i => (linearLaw d i).one t f)).trans (Draw.const ..)
  · intro t u ne f
    rw [rand]
    exact (Draw.cong _ (fun i => (linearLaw d i).two t u ne f)).trans (Draw.const ..)

#print axioms plus
#print axioms allLetters
end MIPStar.GapFormal.Power
