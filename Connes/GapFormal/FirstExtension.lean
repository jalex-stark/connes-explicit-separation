import Connes.GapFormal.FirstSelector

/-! costfirst.tex. Honest extensions and extraction from arbitrary decoder outputs. -/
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

/-- Default zero label for a failed decoding (sec:intermediate). -/
def empty : Wide.Label F := ⟨fun _ => 0,fun _ _ => Degree.const _ _⟩
/-- Choose the decoded label with zero as the fallback (sec:intermediate). -/
def label (l : Wide.Outcome F) := l.getD empty
/-- Evaluate the selected label on a raw point (sec:intermediate). -/
def read (l : Wide.Outcome F) (z : Wide.V F) := (label l).val z
/-- Extract a four-valued answer at each encoded position (sec:intermediate). -/
def recover (l : Wide.Outcome F) (s : Seed.Domain F) :=
  Function.invFun r.sym (read l (grid r (cellOf e s)))
/-- Interpolate a record from its values on the product grid (sec:intermediate). -/
def honest (a : Record F) (z : Wide.V F) :=
  ∑ x, mark (grid r x) z*r.sym (a (position e x))

omit [Fintype F]

/-- The interpolated record satisfies the raw line degree bound (sec:intermediate). -/
lemma legal (a : Record F) : Wide.Legal (honest r e a) := by
  intro d y
  have k (i) : Degree 1 (fun t : F => Wide.shift y d t i) := by
    simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (Degree.const 1 _).add (Wide.linear _)
  exact Degree.sum (v:=fun x t => mark (grid r x) (Wide.shift y d t)*r.sym (a (position e x)))
    (fun x => (mark_path _ _ k).mul (Degree.const 0 _))

/-- Each coordinate has degree at most three in the honest interpolation (sec:intermediate). -/
lemma honest_ind (a : Record F) : Individual 3 (honest r e a) := by
  intro i z
  exact Degree.sum (v:=fun x t => mark (grid r x) (Function.update z i t)*r.sym (a (position e x)))
    (fun x => (mark_small _ i z).mul (Degree.const 0 _))

/-- Package the honest interpolation as a legal label (sec:intermediate). -/
def encode (a : Record F) : Wide.Label F := ⟨honest r e a,legal r e a⟩

/-- On the grid the extension gives the encoded record symbol (sec:intermediate). -/
lemma agrees (a : Record F) (x : Cells) :
    honest r e a (grid r x) = r.sym (a (position e x)) := by
  simp [honest,select]

/-- Extracting an honestly encoded label recovers the record (sec:intermediate). -/
lemma correct (a : Record F) : recover r e (some (encode r e a)) = a := by
  funext s
  simp only [recover,read,label,Option.getD_some,encode]
  rw [agrees,recover_position]
  exact Function.leftInverse_invFun r.sym.injective _

omit [Algebra (ZMod 2) F] [CharP F 2] in
/-- All decoder outcomes have individual degree at most 459 (sec:intermediate). -/
lemma individual (l : Wide.Outcome F) : Individual 459 (read l) := by
  intro i z
  let x := Function.update z i 0
  let d : Wide.V F := Pi.single i 1
  have h (t : F) : Wide.shift x d t = Function.update z i t := by
    funext j
    by_cases e : j = i
    · subst j
      simp [x,d,Wide.shift]
    simp [x,d,Wide.shift,e]
  simp_rw [← h]
  exact (label l).prop d x

#print axioms legal
#print axioms correct
#print axioms individual
end MIPStar.GapFormal.ScalePrice.First
