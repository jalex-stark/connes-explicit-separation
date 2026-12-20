import Connes.GapFormal.LocalCost

/-! Dinur/paper/costexpose.tex, lem:exposed. Telescope the mixed flags while
carrying both the unweighted loss and the tilted mass of a single summary. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.Bridge Connes.Dinur.Transfer
open scoped MatrixOrder
set_option maxHeartbeats 1300000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}
  {r : Rates} {a : Price} {w : X → Y → ℝ}

/-- An individual matched summary across the entire list of flag changes (lem:exposed). -/
theorem LocalCost.telescope (hw : LocalCost G r a w) (ht : G.total ≠ 0)
    (ψ : ι × κ → ℂ) (l : List (Fin n)) (hl : l.Nodup)
    (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ)
    (e : Fin n → A → Sample n X Y → Op ι) (f : Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, LeftAt i M) (hR : ∀ i ∈ l, RightAt i N)
    (he : ∀ i ∈ l, ∀ j a, LeftAt i (e j a)) (hf : ∀ i ∈ l, ∀ j b, RightAt i (f j b))
    (ep : ∀ j a z, 0 ≤ e j a z) (fp : ∀ j b z, 0 ≤ f j b z)
    (et : ∀ j z, ∑ a, e j a z = M z) (ft : ∀ j z, ∑ b, f j b z = N z) :
    Dues r a (∑ i ∈ l.toFinset, miss G ψ i (e i) (f i))
      (potential G ψ M (lastFlag G l N) - potential G ψ (firstFlag G l M) N)
      (∑ i ∈ l.toFinset, shifted G ψ w i M N) := by
  induction l generalizing N f with
  | nil => simp [firstFlag, lastFlag, Dues.zero]
  | cons i l ih =>
    obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hl
    have hi' : i ∈ i :: l := List.mem_cons_self ..
    have mem (j) (h : j ∈ l) : j ∈ i :: l := List.mem_cons_of_mem _ h
    have ne (j) (h : j ∈ l) : j ≠ i := fun hj => hi (hj ▸ h)
    have h₁ := hw.transition ht ψ
      ((hL i hi').first G l hi) (hR i hi')
      (fun x => firstFlag G l (e i x)) (f i)
      (fun x => (he i hi' i x).first G l hi) (hf i hi' i)
      (fun x => first_pos G l (ep i x)) (fp i)
      (first_sum G l (e i) (et i)) (ft i)
    rw [shifted_first G ψ w ht l hi M (fun j hj => hR j (mem j hj)),
      miss_first G ψ ht l hi (e i) (f i) (fun j hj => hf j (mem j hj) i)] at h₁
    have h₂ := ih hnd (eraseR G i N) (fun j b => eraseR G i (f j b))
      (fun j hj => hL j (mem j hj))
      (fun j hj => (hR j (mem j hj)).erase G (ne j hj))
      (fun j hj => he j (mem j hj))
      (fun j hj d b => (hf j (mem j hj) d b).erase G (ne j hj))
      (fun j b => eraseR_pos G (fp j b)) (fun j => erased_sumR G i (f j) (ft j))
    have hs : (∑ j ∈ l.toFinset, miss G ψ j (e j) (fun b => eraseR G i (f j b))) =
        ∑ j ∈ l.toFinset, miss G ψ j (e j) (f j) := by
      refine sum_congr rfl fun j hj => ?_
      exact miss_eraseR G ψ ht (Ne.symm (ne j (List.mem_toFinset.mp hj)))
        (e j) (f j) (he i hi' j)
    have hs' : (∑ j ∈ l.toFinset, shifted G ψ w j M (eraseR G i N)) =
        ∑ j ∈ l.toFinset, shifted G ψ w j M N := by
      refine sum_congr rfl fun j hj => ?_
      exact shifted_erase G ψ w ht (ne j (List.mem_toFinset.mp hj)) (hL i hi') N
    rw [hs',hs] at h₂
    rw [List.toFinset_cons, sum_insert (show i ∉ l.toFinset by simpa using hi),
      sum_insert (show i ∉ l.toFinset by simpa using hi)]
    have z := h₁.add h₂
    rw [add_comm (_ - _) (_ - _), sub_add_sub_cancel] at z
    exact z

#print axioms LocalCost.telescope
end MIPStar.GapFormal.Signal
