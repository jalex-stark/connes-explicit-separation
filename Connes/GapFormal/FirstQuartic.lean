import Connes.GapFormal.FirstDegree

/-! costfirst.tex. Lifted letter bits have degree at most four on every affine path. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)


omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- Quadratic monomials of the lifted coordinates have degree at most four (sec:intermediate). -/
lemma monomial (g : F → Axis → F) (h : ∀ i, Degree 2 (fun t => g t i)) (s : Sym2 Axis) :
    Degree 4 (fun t => mon (g t) s) := by
  induction s using Sym2.inductionOn with
  | _ i j =>
    simp only [mon,Sym2.lift_mk]
    exact (h i).mul (h j)

omit [CharP F 2] [Algebra (ZMod 2) F] [Fintype F] in
/-- A quadratic address on the lifted path has degree at most four (sec:intermediate). -/
lemma quadratic_path (a : Addr F) (g : F → Axis → F)
    (h : ∀ i, Degree 2 (fun t => g t i)) :
    Degree 4 (fun t => a.1+tail a.2 (g t)) := by
  refine (Degree.const 4 a.1).add (Degree.add ?_ ?_)
  · exact Degree.sum (v:=fun i t => a.2.1 i*g t i)
      (fun i => scale _ ((h i).mono (by decide)))
  · exact Degree.sum (v:=fun s t => a.2.2 s*mon (g t) s)
      (fun s => scale _ (monomial g h s))

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (z : F → Wide.V F) (h : ∀ i, Degree 1 (fun t => z t i))

include h
omit [Fintype F] in
/-- Each lifted coordinate has degree at most two along an affine path (sec:intermediate). -/
lemma coord_degree (u : Fin 18) (i : Axis) :
    Degree 2 (fun t => liftCoord r e (z t) u i) :=
  Degree.sum (v:=fun j t => frob F u (e j)*input r (z t) i j)
    (fun _ => scale _ (split_degree r _ (h _)))

/-- The extended question bits have degree at most four along an affine path (sec:intermediate). -/
theorem bit_degree (a : Addr F) (j : Fin 7) :
    Degree 4 (fun t => pointBit r e a (z t) j) := by
  refine Degree.sum (v:=fun u t => frob F u (e.traceDual (seven j))*value r e a (z t) u)
    fun u => scale _ ?_
  exact quadratic_path (liftAddr a u) (fun t => liftCoord r e (z t) u) (coord_degree r e z h u)

#print axioms bit_degree
end MIPStar.GapFormal.ScalePrice.First
