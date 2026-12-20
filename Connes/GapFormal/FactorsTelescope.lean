import Connes.GapFormal.FactorsFlags

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Telescope one matched summary. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur.Bridge Finset
open scoped MatrixOrder
set_option maxHeartbeats 1600000

variable {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- Sum the costs for one matched summary. The right effects change by conditional averaging in
the recursive call, which preserves every later single-position rejection (lem:expose). -/
theorem telescope {G : ∀ i, Game (X i) (Y i) (A i) (B i)} {ρ δ a : ℝ} (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (ψ : ι × κ → ℂ) (l : List (Fin n)) (hl : l.Nodup)
    (M : Sample X Y → Op ι) (N : Sample X Y → Op κ)
    (e : ∀ i, A i → Sample X Y → Op ι) (f : ∀ i, B i → Sample X Y → Op κ)
    (hL : ∀ i ∈ l, LeftAt i M) (hR : ∀ i ∈ l, RightAt i N)
    (he : ∀ i ∈ l, ∀ j a, LeftAt i (e j a)) (hf : ∀ i ∈ l, ∀ j b, RightAt i (f j b))
    (ep : ∀ j a z, 0 ≤ e j a z) (fp : ∀ j b z, 0 ≤ f j b z)
    (et : ∀ j z, ∑ a, e j a z = M z) (ft : ∀ j z, ∑ b, f j b z = N z) :
    (1-ρ) * (a*(1-a)*δ * l.length * joint G ψ M N -
      (1-a) * ∑ i ∈ l.toFinset, miss G ψ i (e i) (f i)) ≤
    a * (potential G ψ M (lastFlag G l N) - potential G ψ (firstFlag G l M) N) := by
  induction l generalizing N f with
  | nil => simp [firstFlag, lastFlag]
  | cons i l ih =>
    obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hl
    have hi' : i ∈ i :: l := List.mem_cons_self ..
    have mem (j) (h : j ∈ l) : j ∈ i :: l := List.mem_cons_of_mem _ h
    have ne (j) (h : j ∈ l) : j ≠ i := fun hj => hi (hj ▸ h)
    have h₁ := transition ψ ht hq hd mc hr hu ha hb
      ((hL i hi').first G l hi) (hR i hi')
      (fun x => firstFlag G l (e i x)) (f i)
      (fun x => (he i hi' i x).first G l hi) (hf i hi' i)
      (fun x => first_pos G l (ep i x)) (fp i)
      (first_sum G l (e i) (et i)) (ft i)
    rw [joint_first G ψ ht l M (fun j hj => hR j (mem j hj)),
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
    rw [joint_eraseR G ψ ht (hL i hi') N, hs] at h₂
    rw [List.length_cons, Nat.cast_succ, List.toFinset_cons,
      sum_insert (show i ∉ l.toFinset by simpa using hi)]
    change _ ≤ a * (potential G ψ M (lastFlag G l (eraseR G i N)) -
      potential G ψ (eraseL G i (firstFlag G l M)) N)
    linarith only [h₁, h₂]

#print axioms telescope

end MIPStar.GapFormal.Independent
