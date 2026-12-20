import Connes.GapFormal.FirstPosition

/-! costfirst.tex. Seven named coordinates of the powered Ticket game. -/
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

/-- Select seven coordinates from the binary basis (sec:intermediate). -/
def seven : Fin 7 ↪ Fin 18 := Fin.castLEEmb (by decide)
/-- Read the seven chosen bits of a field element (sec:intermediate). -/
def keep (x : F) : Hash.Bits := fun i => e.equivFun x (seven i)
/-- Project a field value onto the 128 question symbols (sec:intermediate). -/
def address : Projection F F (Fin 128) where
  π := AddMonoidHom.id _
  onto := Function.surjective_id
  name := fun x => Hash.rename (keep e x)
  law u := by
    have h (x y : F) : keep e (x+y) = keep e x + keep e y := by
      funext j; simp only [keep,map_add,Pi.add_apply]
    have k : Function.Surjective (keep e) := by
      intro a
      refine ⟨e.equivFun.symm (Function.extend seven a 0),?_⟩
      unfold keep
      rw [LinearEquiv.apply_symm_apply]
      exact funext fun i => seven.injective.extend_apply _ _ i
    exact (Lists.push (keep e) h k (fun b => u (Hash.rename b))).trans
      (uniform_equiv Hash.rename u)

/-- Address type for the first quadratic power (sec:intermediate). -/
abbrev Addr (F : Type) := Seed.Addr F
/-- Four-valued answers at all sites of the first power (sec:intermediate). -/
abbrev Record (F : Type) := Seed.Domain F → Fin 4
/-- Quadratic power of the recoded Ticket game (sec:intermediate). -/
def original [DecidableEq F] := powered (address e) (address e) (Fin 16) Seed.G

omit [CharP F 2] in
/-- The first powered game has finite value at most one in two hundred thousand
(sec:intermediate). -/
theorem loss [DecidableEq F] (q : Fintype.card F = 2^18) :
    (original e).qValue ≤ 1/200000 :=
  Seed.first _ q

omit [CharP F 2] in
/-- Preserve the commuting witness data in the powered game (sec:intermediate). -/
theorem perfect [DecidableEq F] : Mirrors (original e).V := Seed.mirrors _

/-- Letter sampled from the quadratic address at a position (sec:intermediate). -/
def letter (a : Addr F) := word (M:=Fin 16) (address e) a

omit [CharP F 2] in
/-- Acceptance is equivalent to winning the recoded game at every position (sec:intermediate). -/
lemma accepts [DecidableEq F] (a b : Addr F) (u v : Record F) :
    (original e).V a b u v = true ↔
      ∀ s, Seed.G.V (letter e a s) (letter e b s) (u s) (v s) = true := by
  unfold original powered game
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

#print axioms loss
#print axioms perfect
#print axioms accepts
end MIPStar.GapFormal.ScalePrice.First
