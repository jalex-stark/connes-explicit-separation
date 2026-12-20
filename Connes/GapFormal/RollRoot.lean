import Connes.GapFormal.RollNeed

/-! costtranscript.tex prop:correction. Resampling and the individual root charge. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))


/-- Exchange the current coordinate with a fresh field element (prop:correction). -/
def changeAt (j : Step) (a : Wide.V F × F) : Wide.V F × F :=
  (Function.update a.1 j a.2,a.1 j)

omit [Field F] [Fintype F] in
/-- Swapping in the fresh challenge is an involution (prop:correction). -/
lemma changeAt_inv (j : Step) : Function.Involutive (changeAt (F:=F) j) := by
  intro a
  simp [changeAt,Function.update_idem]

/-- Replacing a coordinate by a uniform field element preserves the law (prop:correction). -/
theorem refresh (j : Step) (v : Wide.V F → ℝ) :
    (Pts).E (fun z => (Par).E fun t => v (Function.update z j t)) = (Pts).E v := by
  have e := exchange (Function.Involutive.toPerm _ (changeAt_inv (F:=F) j)) (fun z => v z.1)
  simpa only [Draw.const] using e

/-- Compute the incoming sum and outgoing evaluation of one reported polynomial
(prop:correction). -/
def readPair (E : Fin 4 ↪ F) (t : F) (v : Report F) : F × F :=
  (checksum E (fun t => evalAt (n:=68) t v),evalAt (n:=68) t v)

/-- Bound agreement of distinct polynomials by their degree over the field size
(prop:correction). -/
lemma roots {f h : F → F} {n : ℕ} (q : Fintype.card F = 2^18)
    (d : Degree n f) (e : Degree n h) (ne : f ≠ h) :
    (Par).E (fun t => if f t = h t then 1 else 0) ≤ n/262144 := by
  have b : Degree n (fun x => f x-h x) := by
    obtain ⟨a,ha,r⟩ := d
    obtain ⟨c,hc,s⟩ := e
    exact ⟨a-c,(Polynomial.natDegree_sub_le ..).trans (max_le ha hc),
      fun x => by rw [Polynomial.eval_sub,r,s]⟩
  obtain ⟨t,l⟩ := Function.ne_iff.mp ne
  simpa only [sub_eq_zero] using zero_bound q b (a:=t) (sub_ne_zero.mpr l)
namespace Rules
variable (s : Rules F G) (g : G)

/-- Root allowance at the last excessive stage and at all other stages (prop:correction). -/
def rate (j : Step) : ℝ := if s.start g = j.val+1 then 1839/262144 else 68/262144

/-- The root allowance is nonnegative (prop:correction). -/
lemma rate_pos (j : Step) : 0 ≤ s.rate g j := by unfold rate; split <;> norm_num

/-- Bound the chance of one correcting edge after resampling its challenge (prop:correction). -/
theorem individual (q : Fintype.card F = 2^18) (j : Step) (z : Wide.V F) (v : Report F) :
    (Par).E (fun t => if s.edge g j (Function.update z j t) (readPair s.alphabet t v)
      then 1 else 0) ≤ s.rate g j *
        (if s.need g j z (checksum s.alphabet (fun t => evalAt (n:=68) t v)) then 1 else 0) := by
  let f := fun t => evalAt (n:=68) t v
  have d : Degree 68 f := ⟨Wire.poly (n:=68) v,poly_degree (n:=68) v,fun _ => rfl⟩
  simp only [edge,readPair,s.before,s.output,s.same,Function.update_self]
  split_ifs with k
  · simp only [k,true_and,mul_one]
    unfold rate
    rcases k.2 with h|h
    · rw [if_neg (by omega)]
      have ne : s.poly j z g ≠ f := fun i => h.2 (by rw [s.input,i])
      simpa only [Nat.cast_ofNat] using roots q (s.short g j h.1 z) d ne
    · rw [if_pos h.1]
      have ne : s.poly j z g ≠ f := fun i => h.2 (i.symm ▸ d)
      simpa only [Nat.cast_ofNat] using roots q (s.degree j z g) (d.mono (by decide)) ne
  simp [k,Draw.const]

#print axioms individual
end Rules
#print axioms refresh
end MIPStar.GapFormal.ScalePrice.First.Stage
