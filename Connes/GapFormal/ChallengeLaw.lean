import Connes.GapFormal.WireDraw

/-! Dinur/paper/costtranscript.tex. Splice a past seed and a
fresh vector at the inspection stage. The full question law does not
reveal the stage, and the current challenge is uniform. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
variable [Nonempty F]

/-- Transport a uniform draw across a finite equivalence (sec:sums). -/
lemma uniform_equiv [Nonempty X] [Nonempty Y] (e : X ≃ Y) (v : Y → ℝ) :
    (Draw.uniform X).E (fun x => v (e x)) = (Draw.uniform Y).E v := by
  simp only [Draw.uniform,Draw.E,← Finset.mul_sum,Fintype.card_congr e,e.sum_comp]

/-- Evaluate the uniform product law by iterated uniform averages (sec:sums). -/
lemma uniform_prod [Nonempty X] [Nonempty Y] (v : X × Y → ℝ) :
    (Draw.uniform (X × Y)).E v =
    (Draw.uniform X).E fun x => (Draw.uniform Y).E fun y => v (x,y) := by
  simp only [Draw.uniform,Draw.E,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    mul_inv,Finset.mul_sum,mul_assoc]

/-- Exchange the order of uniform draws (sec:sums). -/
lemma exchange [Nonempty X] [Nonempty Y] (e : Equiv.Perm (X × Y)) (v : X × Y → ℝ) :
    (Draw.uniform X).E (fun x => (Draw.uniform Y).E (fun y => v (e (x,y)))) =
    (Draw.uniform X).E fun x => (Draw.uniform Y).E (fun y => v (x,y)) := by
  simpa only [uniform_prod] using uniform_equiv e v

/-- Exchange the two suffixes at the selected stage (sec:sums). -/
def shuffle (j : Fin 18) (z : Point F × Point F) : Point F × Point F :=
  (fun i => if i < j then z.2 i else z.1 i,fun i => if i < j then z.1 i else z.2 i)

omit [Fintype F] [Nonempty F] in
/-- Exchanging the suffixes is an involution (sec:sums). -/
lemma shuffle_inv (j : Fin 18) : Function.Involutive (shuffle (F:=F) j) := by
  intro z
  apply Prod.ext <;> funext i <;> by_cases h : i < j <;> simp [shuffle,h]

/-- Splicing a fresh suffix restores the full continuation law (sec:sums). -/
lemma merged (j : Fin 18) (v : Packet F → ℝ) :
    (Draw.uniform (Point F)).E (fun u => (Protocol.data F).E (fun z => v (join j u z))) =
    (Protocol.data F).E v := by
  have e := exchange (Function.Involutive.toPerm _ (shuffle_inv (F:=F) j))
    (fun z => (Draw.uniform Index).E fun b => v (z.2,b))
  simp only [Draw.const] at e
  simp only [Protocol.data,Draw.product_E]
  exact e

/-- Exchange a scalar with the specified coordinate of a challenge vector (sec:sums). -/
def turn (j : Fin 18) (z : F × Point F) : F × Point F :=
  (z.2 j,Function.update z.2 j z.1)

omit [Fintype F] [Nonempty F] in
/-- Exchanging the current challenge twice restores the original sample (sec:sums). -/
lemma turn_inv (j : Fin 18) : Function.Involutive (turn (F:=F) j) := by
  intro z
  simp [turn,Function.update_idem]

/-- The challenge at a fixed coordinate is uniform (sec:sums). -/
lemma present (j : Fin 18) (v : F → ℝ) :
    (Draw.uniform (Point F)).E (fun z => v (z j)) = (Draw.uniform F).E v := by
  have e := exchange (Function.Involutive.toPerm _ (turn_inv (F:=F) j)) (fun z => v z.1)
  change (Draw.uniform F).E (fun _ => (Draw.uniform (Point F)).E fun z => v (z j)) =
    (Draw.uniform F).E fun x => (Draw.uniform (Point F)).E (fun _ => v x) at e
  simpa only [Draw.const] using e

#print axioms merged
#print axioms present
end MIPStar.GapFormal.ScalePrice.Wire
