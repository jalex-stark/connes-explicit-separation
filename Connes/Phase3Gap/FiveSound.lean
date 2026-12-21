import Connes.Phase3Gap.FiveFrame

/-! On the ten active questions the outer square leaves exactly a mask.
Its three representatives are connected to every active question. -/
namespace MIPStar.Connes.Phase3Gap.Five
open Square Crown Amplify
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {n m d k r b : ℕ} {T : Rect d k} {δ : ℝ} {v : V}
  {P : Site → Meter Reply d} {R : Site → Meter Reply k}
  {p : Plan 10 10 n m} {c : Weft.Play n m}

theorem restrict (s : Errors (outer.pass full) (wrap v) P R T δ) :
    Errors reach v (fun i => P (slot i)) (fun j => R (slot j)) T δ := by
  refine ⟨s.pos,?_⟩
  intro U W _ _ _ _ i j h f g a b bad
  apply s.hit (slot i) (slot j) ⟨trivial,h⟩ f g a b
  intro u z hu hz
  simpa only [wrap,active_slot,Bool.true_and,if_true,number_slot] using bad u z hu hz

structure Result (a : CGame) (b : ℕ) : Prop where
  valid : a.IsValid
  nX : a.nX = 5
  nY : a.nY = 5
  nA : a.nA = 34
  nB : a.nB = 34
  weights : a.weights.length = 25
  co : a.coValue = 1
  q : a.qValue ≤ 1 - tiny b
  strict : a.qValue < 1

#print axioms restrict
end
end MIPStar.Connes.Phase3Gap.Five
