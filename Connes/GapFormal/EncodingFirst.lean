import Connes.GapFormal.EncodingData

/-! costpacked.tex. One spin plus a transposed array fits the merged prompt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed First
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable (i : Side)

/-- Fit the first role by combining the slot array with the spin (sec:packed). -/
lemma first (d : w.d = switches w.e) : Fits w i (.one : Role L) := by
  obtain ⟨l,f,k⟩ := Wiring.data_input w.r w.e w.c i w.G.q
  have t : Fintype.card J * 60347 + 176947200 ≤ Second.cost (.one : Role L) * 65536 := by
    rw [slots]
    change 65536*60347+176947200 ≤ 63047*65536
    decide
  let r := (Input.vec J l).prod (Input.fields Width.board)
  refine ⟨project r arrange arranged t,?_⟩
  intro T c z hz
  have e : r.Has c (fun x => arrange (z x)) := hz
  have g := (Input.full_fields Width.board).get e.snd
  have u := (Input.Full.vec f).get e.fst
  have v : View c (fun x => (z x).1.1.1) := View.array fun j => (u.atIndex j).fst
  exact ⟨v.pair g,View.array fun j => (u.atIndex j).snd,observe w i d k e.fst⟩

/-- All six field budgets are attainable by legal cubic records (sec:packed). -/
theorem per_role (d : w.d = switches w.e) (k : Role L) : Fits w i k := by
  cases k with
  | one => exact first w i d
  | two => exact second w i
  | three j => exact third w i j
  | ask => exact joint w i
  | mirror => exact mirror w i
  | ref j => exact reference w i d j

#print axioms first
#print axioms per_role
end MIPStar.GapFormal.ScalePrice.Encoding
