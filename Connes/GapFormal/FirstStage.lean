import Connes.GapFormal.FirstSeparate

/-! costtranscript.tex sec:sums. Exact claims at all 153 stages. -/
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

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
namespace Stage
/-- Prefix of the challenge vector before a stage (sec:sums). -/
abbrev Past (F : Type) (j : Fin 153) := Fin j.val → F
/-- Restrict the full vector to its prefix (sec:sums). -/
def past (j : Fin 153) (u : Wide.V F) : Past F j := fun i => u ⟨i.val,lt_trans i.isLt j.isLt⟩
/-- Coefficients of a reported polynomial of degree at most 68 (sec:sums). -/
abbrev Report (F : Type) := Fin 69 → F

/-- All assignments of four-valued grid symbols (sec:sums). -/
abbrev Grid := Cells
/-- Grid assignments on the suffix starting at a node (sec:sums). -/
abbrev Rest (j : Fin 154) := {i : Fin 153 // j.val ≤ i.val} → Fin 4

/-- Identify the full grid with the suffix at node zero (sec:sums). -/
def firstGrid : Grid ≃ Rest 0 where
  toFun v i := v i
  invFun w i := w ⟨i,Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attach the current symbol to the remaining suffix (sec:sums). -/
def combine (j : Fin 153) (a : Fin 4) (v : Rest j.succ) : Rest j.castSucc :=
  fun i => if h : j.val+1 ≤ i.val.val then v ⟨i.val,h⟩ else a

/-- Split a suffix assignment into its next symbol and the rest (sec:sums). -/
def peel (j : Fin 153) : (Fin 4 × Rest j.succ) ≃ Rest j.castSucc where
  toFun v := combine j v.1 v.2
  invFun v := (v ⟨j,le_rfl⟩,fun i => v ⟨i.val,le_trans (Nat.le_succ _) i.property⟩)
  left_inv v := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact dif_neg (Nat.not_succ_le_self _)
    · exact dif_pos i.property
  right_inv v := by
    funext i
    change combine j _ _ i = _
    unfold combine
    split
    · rfl
    · have m : i.val = j := Fin.ext (by have := i.property; simp at this; omega)
      exact congrArg v (Subtype.ext m.symm)

variable (E : Fin 4 ↪ F)
/-- Embed a complete symbol assignment in the field point space (sec:sums). -/
def grid (u : Grid) : Wide.V F := fun i => E (u i)

/-- Keep the fixed prefix and fill the remaining positions with grid symbols (sec:sums). -/
def fill (j : Fin 154) (z : Wide.V F) (w : Rest j) : Wide.V F :=
  fun i => if h : j.val ≤ i.val then E (w ⟨i,h⟩) else z i

/-- Sum over the possible remaining suffixes at a node (sec:sums). -/
def claims (f : Wide.V F → F) (z : Wide.V F) (j : Fin 154) := ∑ v : Rest j, f (fill E j z v)

/-- The first claim is the complete grid sum (sec:sums). -/
lemma initial (f : Wide.V F → F) (z : Wide.V F) : claims E f z 0 = ∑ u, f (grid E u) := by
  rw [claims,← firstGrid.sum_comp]
  refine sum_congr rfl fun i _ => congrArg f ?_
  funext j
  simp [fill,firstGrid,grid]

/-- The last claim evaluates the polynomial at the challenge point (sec:sums). -/
lemma terminal (f : Wide.V F → F) (z : Wide.V F) :
    claims E f z (Fin.last 153) = f z := by
  letI : IsEmpty {i : Fin 153 // (Fin.last 153).val ≤ i.val} :=
    ⟨fun i => (Nat.not_le.mpr i.val.isLt) i.property⟩
  rw [claims,Fintype.sum_unique]
  apply congrArg f
  funext i
  exact dif_neg (Nat.not_le.mpr i.isLt)

variable (E : Fin 4 ↪ F) (j : Fin 153) (z : Wide.V F) (v : Rest j.succ)

/-- Extend the prefix by zero to a full challenge vector (sec:sums). -/
def previous (j : Fin 153) (u : Past F j) : Wide.V F :=
  fun i => if h : i.val < j.val then u ⟨i.val,h⟩ else 0

/-- Insert a variable challenge between the prefix and the remaining suffix (sec:sums). -/
def replace (u : Past F j) (v : Rest j.succ) (t : F) :=
  Function.update (fill E j.succ (previous j u) v) j t

/-- Inserting the true challenge gives the next filled point (sec:sums). -/
lemma next_fill :
    replace E j (past j z) v (z j) = fill E j.succ z v := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill]
  rw [replace,Function.update_of_ne e]
  unfold fill
  simp only [Fin.val_succ]
  split
  · rfl
  · have h : i.val < j.val := by omega
    simp only [previous,dif_pos h,past]

/-- Inserting each grid value recovers the previous filled point (sec:sums). -/
lemma prev_fill (a : Fin 4) :
    fill E j.castSucc z (combine j a v) = replace E j (past j z) v (E a) := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill,combine]
  rw [replace,Function.update_of_ne e]
  by_cases h : i.val < j.val
  · have t : ¬ j.val+1 ≤ i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_neg t,dif_neg (not_le.mpr h),
      previous,dif_pos h,past]
  · have m : j.val < i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_pos m.le,
      dif_pos (show j.val+1 ≤ i.val from m),combine]

variable (f : Wide.V F → F)
/-- Sum over all suffixes leaving the current coordinate free (sec:sums). -/
def partialAt (u : Past F j) (t : F) := ∑ v : Rest j.succ, f (replace E j u v t)

/-- The next claim is the partial polynomial at the sampled challenge (sec:sums). -/
lemma current : claims E f z j.succ = partialAt E j f (past j z) (z j) := by
  simp only [claims,partialAt,next_fill]

/-- The prior claim is its sum over the four embedded values (sec:sums). -/
lemma prior : claims E f z j.castSucc = ∑ i, partialAt E j f (past j z) (E i) := by
  rw [claims,← (peel j).sum_comp,Fintype.sum_prod_type]
  simp only [peel,Equiv.coe_fn_mk,prev_fill,partialAt]

/-- A partial polynomial within the degree bound has a coefficient report (sec:sums). -/
theorem reportable (u : Past F j) (h : Individual 68 f) :
    ∃ a : Report F, ∀ t, evalAt (n:=68) t a = partialAt E j f u t := by
  exact Degree.letters (Degree.sum
    (v:=fun v t => f (replace E j u v t)) (fun v => h j (fill E j.succ (previous j u) v)))

#print axioms current
#print axioms prior
#print axioms reportable
end Stage
end MIPStar.GapFormal.ScalePrice.First
