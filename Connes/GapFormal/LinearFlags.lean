import Connes.GapFormal.LinearTest

/-! Dinur/paper/costrest.tex eq:inspect. The same arbitrary signed payment
is propagated through each of the opposite-side erasures. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample
open Signal Connes.Dinur.Bridge Finset
open scoped MatrixOrder
set_option maxHeartbeats 1100000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}
  {k : X → Y → A → B → ℝ} {t : ℝ}

/-- An individual matched summary across the entire list of flag changes (eq:inspect). -/
theorem UnitCost.telescope (hw : UnitCost G k t) (ht : G.total ≠ 0)
    (ψ : ι × κ → ℂ) (l : List (Fin n)) (hl : l.Nodup)
    (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ)
    (e : Fin n → A → Sample n X Y → Op ι) (f : Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, LeftAt i M) (hR : ∀ i ∈ l, RightAt i N)
    (he : ∀ i ∈ l, ∀ j a, LeftAt i (e j a)) (hf : ∀ i ∈ l, ∀ j b, RightAt i (f j b))
    (ep : ∀ j a z, 0 ≤ e j a z) (fp : ∀ j b z, 0 ≤ f j b z)
    (et : ∀ j z, ∑ a, e j a z = M z) (ft : ∀ j z, ∑ b, f j b z = N z) :
    (∑ i ∈ l.toFinset, valueAt G k ψ i (e i) (f i)) ≤
      t * (potential (copies n G) ψ M (lastFlag (copies n G) l N) - potential (copies n G) ψ (firstFlag (copies n G) l M) N) := by
  induction l generalizing N f with
  | nil => simp [firstFlag,lastFlag]
  | cons i l ih =>
    obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hl
    have hi' : i ∈ i :: l := List.mem_cons_self ..
    have mem (j) (h : j ∈ l) : j ∈ i :: l := List.mem_cons_of_mem _ h
    have ne (j) (h : j ∈ l) : j ≠ i := fun hj => hi (hj ▸ h)
    have h₁ := hw.transition ψ ht
      ((hL i hi').first (copies n G) l hi) (hR i hi')
      (fun x => firstFlag (copies n G) l (e i x)) (f i)
      (fun x => (he i hi' i x).first (copies n G) l hi) (hf i hi' i)
      (fun x => first_pos (copies n G) l (ep i x)) (fp i)
      (first_sum (copies n G) l (e i) (et i)) (ft i)
    have hval : valueAt G k ψ i (fun u => firstFlag (copies n G) l (e i u)) (f i) =
        valueAt G k ψ i (e i) (f i) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      exact shifted_first G ψ _ ht l hi _ (fun j hj => hf j (mem j hj) i v)
    rw [hval] at h₁
    have h₂ := ih hnd (eraseR (copies n G) i N) (fun j b => eraseR (copies n G) i (f j b))
      (fun j hj => hL j (mem j hj))
      (fun j hj => (hR j (mem j hj)).erase (copies n G) (ne j hj))
      (fun j hj => he j (mem j hj))
      (fun j hj d b => (hf j (mem j hj) d b).erase (copies n G) (ne j hj))
      (fun j b => eraseR_pos (copies n G) (fp j b)) (fun j => erased_sumR (copies n G) i (f j) (ft j))
    have hs : (∑ j ∈ l.toFinset, valueAt G k ψ j (e j) (fun b => eraseR (copies n G) i (f j b))) =
        ∑ j ∈ l.toFinset, valueAt G k ψ j (e j) (f j) := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      exact shifted_erase G ψ _ ht (ne j (List.mem_toFinset.mp hj)) (he i hi' j u) _
    rw [hs] at h₂
    rw [List.toFinset_cons,sum_insert (show i ∉ l.toFinset by simpa using hi)]
    change _ ≤ t * (potential (copies n G) ψ M (lastFlag (copies n G) l (eraseR (copies n G) i N)) -
      potential (copies n G) ψ (eraseL (copies n G) i (firstFlag (copies n G) l M)) N)
    linarith only [h₁,h₂]

end MIPStar.GapFormal.ScalePrice
