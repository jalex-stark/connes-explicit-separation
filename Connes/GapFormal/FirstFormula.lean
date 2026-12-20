import Connes.GapFormal.FirstPower

/-! costfirst.tex. Polynomial extensions of the seven observed bits of an address. -/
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

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

/-- Use the appropriate quadratic extractor for each bit of a symbol (sec:intermediate). -/
def splitBit (i : Fin 2) (x : F) := if i = 0 then r.high x else Root.low x
/-- Extract a binary coordinate polynomial from the point variables (sec:intermediate). -/
def input (z : Wide.V F) (i : Axis) (j : Fin 18) :=
  splitBit r (part j).2 (z (slot (i,(part j).1)))
/-- Form a Frobenius conjugate of a coordinate using the bit polynomials (sec:intermediate). -/
def liftCoord (z : Wide.V F) (t : Fin 18) (i : Axis) :=
  ∑ j, frob F t (e j)*input r z i j
/-- Apply the designated Frobenius iterate to the address coefficients (sec:intermediate). -/
def liftAddr (a : Addr F) (t : Fin 18) : Addr F :=
  (frob F t a.1,(frob F t ∘ a.2.1,frob F t ∘ a.2.2))

/-- Evaluate the transformed quadratic address on the lifted point coordinates
(sec:intermediate). -/
def value (a : Addr F) (z : Wide.V F) (t : Fin 18) :=
  frob F t a.1 + tail (liftAddr a t).2 (liftCoord r e z t)
/-- Extend an observed address bit using the trace dual (sec:intermediate). -/
def pointBit (a : Addr F) (z : Wide.V F) (i : Fin 7) :=
  ∑ t : Fin 18, frob F t (e.traceDual (seven i))*value r e a z t

omit [Fintype F] in
/-- The bit extractor agrees with the code on legal symbols (sec:intermediate). -/
lemma split_exact (i : Fin 2) (a : Fin 4) :
    splitBit r i (r.sym a) = ↑₂ (code a i) := by
  fin_cases i
  · exact r.pack_high _
  · exact r.pack_low _

omit [Fintype F] in
/-- The lifted coordinate has the required Frobenius value on the grid (sec:intermediate). -/
lemma coord_exact (x : Cells) (t : Fin 18) :
    liftCoord r e (grid r x) t = frob F t ∘ coords (position e x) := by
  funext i
  simp only [liftCoord,Function.comp_apply,raised_coord e x i t,input,grid,split_exact,bits]

omit [Fintype F] [Algebra (ZMod 2) F] in
/-- Frobenius commutes with each quadratic monomial (sec:intermediate). -/
lemma lifted (x : Axis → F) (t : Fin 18) (s : Sym2 Axis) :
    mon (frob F t ∘ x) s = frob F t (mon x s) := by
  induction s using Sym2.inductionOn with
  | _ i j => simp only [mon,Sym2.lift_mk,Function.comp_apply,map_mul]

/-- On the grid the lifted address evaluates to the conjugated raw value (sec:intermediate). -/
lemma value_exact (a : Addr F) (x : Cells) (t : Fin 18) :
    value r e a (grid r x) t = frob F t (raw (address e) a (position e x)) := by
  rw [value,coord_exact]
  change _ = frob F t (a.1+tail a.2 (coords (position e x)))
  simp only [tail,liftAddr,Power.linear,lifted,Function.comp_apply,map_add,map_sum,map_mul]

/-- The extended address bit agrees with the sampled bit on every grid point (sec:intermediate). -/
theorem bit_exact (q : Fintype.card F = 2^18) (a : Addr F) (x : Cells) (i : Fin 7) :
    pointBit r e a (grid r x) i = ↑₂ (Hash.rename.symm (letter e a (position e x)) i) := by
  have k : letter e a (position e x) =
      Hash.rename (keep e (raw (address e) a (position e x))) := rfl
  simp only [pointBit,value_exact,k,Equiv.symm_apply_apply,keep,projection_formula e q]

#print axioms bit_exact
end MIPStar.GapFormal.ScalePrice.First
