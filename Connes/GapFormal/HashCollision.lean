import Connes.GapFormal.TraceColumns

/-! Dinur/paper/costreuse.tex and costweighted.tex. Exactly one
collision at fixed norm coefficient and the two-collision moment
with a shared uniform norm coefficient. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]

variable [Fintype F] (q : Fintype.card F = 2^18)
variable (π : K F →+ Bits) (hπ : Function.Surjective π)

/-- Seven-bit batch readout from a trace and a shared multiple of the norm (sec:reuse). -/
def compress (r : F) (a : K F) (x : F) : Seven :=
  rename (π (tr q (r*x) + a*norm q x))

/-- Indicator of equal compressed values (sec:reuse). -/
def hit (k : F → Seven) (x y : F) : ℝ := if k y = k x then 1 else 0
/-- Indicator that the additive projection kills a subfield element (sec:reuse). -/
def indicator (t : K F) : ℝ := if π t = 0 then 1 else 0

/-- A coincidence of readouts is equivalent to a projected column being zero (sec:reuse). -/
lemma collision (x y r : F) (a : K F) :
    hit (compress q π r a) x y = indicator π (column q x (y-x) (r,a)) := by
  have he : column q x (y-x) (r,a) =
      (tr q (r*y)+a*norm q y)-(tr q (r*x)+a*norm q x) := by
    simp only [column,step,add_sub_cancel,mul_sub,sub]
    ring
  rw [he]
  simp only [hit,compress,rename.injective.eq_iff,indicator,map_sub,sub_eq_zero]

include hπ in
/-- Translation preserves the uniform probability of a zero projection (sec:reuse). -/
lemma average (b : K F) :
    (Draw.uniform (K F)).E (fun t => indicator π (t+b)) = chi := by
  refine (uniform_equiv (Equiv.addRight b) (indicator π)).trans ?_
  exact (uniform π hπ (fun x => if x = 0 then 1 else 0)).trans (coin _)

include hπ in
/-- A uniform subfield element projects to zero with probability one in 128 (sec:reuse). -/
lemma basic : (Draw.uniform (K F)).E (indicator π) = chi :=
  (uniform π hπ (fun x => if x = 0 then 1 else 0)).trans (coin _)

include hπ in
/-- At any fixed norm coefficient the trace draw gives the single-pair collision probability
(sec:reuse). -/
theorem one {x y : F} (h : y ≠ x) (a : K F) :
    (Draw.uniform F).E (fun r => hit (compress q π r a) x y) = chi := by
  simp_rw [collision]
  have e : Function.Surjective (fun r => tr q (r*(y-x))) :=
    fun b => one_col q (sub_ne_zero.mpr h) b
  exact (Lists.push _ (fun i j => by rw [add_mul,add]) e
    (fun t => indicator π (t+a*step q x (y-x)))).trans (average π hπ _)

/-- The difference column is additive in both key components together (sec:reuse). -/
lemma column_add (x u : F) (b c : F × K F) :
    column q x u (b+c) = column q x u b + column q x u c := by
  simp only [column,Prod.fst_add,Prod.snd_add,add_mul,add]
  ring

include hπ in
/-- Averaging over the shared norm coefficient gives the product probability for two distinct
differences (sec:reuse). -/
theorem two {x y z : F} (h : y ≠ x) (k : z ≠ x) (e : z ≠ y) :
    (Draw.uniform F).E (fun r => (Draw.uniform (K F)).E (fun a =>
      hit (compress q π r a) x y*hit (compress q π r a) x z)) = chi*chi := by
  have p := two_col q x (sub_ne_zero.mpr h) (sub_ne_zero.mpr k)
    (sub_left_inj.not.mpr e)
  have m := Lists.push _ (fun i j => Prod.ext (column_add q x (y-x) i j)
    (column_add q x (z-x) i j)) p (fun v => indicator π v.1*indicator π v.2)
  simp only [uniform_prod,Draw.scale,Draw.scale',basic π hπ] at m
  simp only [collision]
  exact m

#print axioms collision
#print axioms one
#print axioms two
end MIPStar.GapFormal.ScalePrice.Hash
