import Connes.GapFormal.FactorsCost

/-! Dinur/paper/costexpose.tex, eq:nu. During a transition only the current
coordinate carries the change of law. It survives erasures at all other indices. -/
noncomputable section

namespace MIPStar.GapFormal.Signal
open Independent hiding Sample
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
set_option maxHeartbeats 900000

variable {n : ℕ} {X Y A B ι κ : Type} {i j : Fin n}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  (G : Game X Y A B) (ψ : ι × κ → ℂ) (w : X → Y → ℝ)
  {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- Unnormalized mass of one common value at the shifted law. -/
def shifted (i : Fin n) (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ) : ℝ :=
  expect (copies n G) fun z => w (z i).1 (z i).2 * pair ψ (M z) (N z)

/-- Evaluate the shifted mass by resampling the tilted coordinate. -/
lemma shifted_rows (ht : G.total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect (copies n G) (fun z => avg G (fun x y => w x y * pair ψ (row i M z x) (col i N z y))) =
      shifted G ψ w i M N := by
  simpa only [hL.row_eq, hR.col_eq, update_self, shifted] using
    resample (copies n G) (fun _ => ht) i (fun z => w (z i).1 (z i).2 * pair ψ (M z) (N z))

/-- Applying the first flag away from the tilted position preserves its mass. -/
lemma shifted_first [Nonempty X] (ht : G.total ≠ 0) (l : List (Fin n)) (hi : i ∉ l)
    (M : Sample n X Y → Op ι) (h : ∀ j ∈ l, RightAt j N) :
    shifted G ψ w i (firstFlag (copies n G) l M) N = shifted G ψ w i M N := by
  let R (z : Sample n X Y) := w (z i).1 (z i).2 • N z
  have hr (j) (hj : j ∈ l) : RightAt j R := by
    intro z x x' y
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp only [R,update_of_ne ne,h j hj z x x' y]
  simpa only [shifted,joint,R,pair_smul_r] using joint_first (copies n G) ψ (fun _ => ht) l M hr

/-- Averaging another right coordinate preserves the tilted mass. -/
lemma shifted_erase [Nonempty Y] (ht : G.total ≠ 0) (ne : j ≠ i)
    (h : LeftAt i M) (N : Sample n X Y → Op κ) :
    shifted G ψ w j M (eraseR (copies n G) i N) = shifted G ψ w j M N := by
  let L (z : Sample n X Y) := w (z j).1 (z j).2 • M z
  have hl : LeftAt i L := by
    intro z x y y'
    simp only [L,update_of_ne ne,h z x y y']
  simpa only [shifted,joint,L,pair_smul_l] using joint_eraseR (copies n G) ψ (fun _ => ht) hl N

end MIPStar.GapFormal.Signal

/-! Dinur/paper/costrest.tex eq:inspect. Allow a real linear functional
of the local answer statistics. This includes both the mass under the
changed density and the charge only on active comparisons. -/
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample

section
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (k : X → Y → A → B → ℝ) (ψ : ι × κ → ℂ)

/-- A linear functional on a branch with operator-valued refinements. -/
def value (e : X → A → Op ι) (f : Y → B → Op κ) :=
  avg G fun x y => ∑ u, ∑ v, k x y u v * pair ψ (e x u) (f y v)

/-- The corresponding quantity at coordinate i of a whole word. -/
def valueAt (i : Fin n) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) :=
  ∑ u, ∑ v, shifted G ψ (fun x y => k x y u v) i (e u) (f v)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Rewrite the fresh linear statistic as an expectation over the full question string. -/
lemma valueAt_eq (i : Fin n) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) :
    valueAt G k ψ i e f =
      expect (copies n G) (fun z => ∑ u, ∑ v, k (z i).1 (z i).2 u v * pair ψ (e u z) (f v z)) := by
  simp only [valueAt,shifted,expect_sum]

variable [Nonempty X] [Nonempty Y]

/-- One-trial analytic requirement before any exposure of the other slots. -/
def UnitCost (t : ℝ) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (φ : U × V → ℂ) (M : X → Op U) (N : Y → Op V)
    (e : X → A → Op U) (f : Y → B → Op V),
    (∀ x u, 0 ≤ e x u) → (∀ y v, 0 ≤ f y v) →
    (∀ x, ∑ u, e x u = M x) → (∀ y, ∑ v, f y v = N y) →
    value G k φ e f ≤ t * (leftCost G φ M N + rightCost G φ M N)

variable {G k} {t : ℝ} {i : Fin n}

/-- Control one linear test by the corresponding change of entropy potential. -/
theorem UnitCost.transition (h : UnitCost G k t) (ht : G.total ≠ 0)
    {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}
    (hL : LeftAt i M) (hR : RightAt i N)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (he : ∀ u, LeftAt i (e u)) (hf : ∀ v, RightAt i (f v))
    (ep : ∀ u z, 0 ≤ e u z) (fp : ∀ v z, 0 ≤ f v z)
    (et : ∀ z, ∑ u, e u z = M z) (ft : ∀ z, ∑ v, f v z = N z) :
    valueAt G k ψ i e f ≤ t *
      (potential (copies n G) ψ M (eraseR (copies n G) i N) - potential (copies n G) ψ (eraseL (copies n G) i M) N) := by
  rw [← potential_step ψ (fun _ => ht) hL hR,← expect_scale,valueAt_eq,← resample (copies n G) (fun _ => ht) i
    (fun z => ∑ u, ∑ v, k (z i).1 (z i).2 u v * pair ψ (e u z) (f v z))]
  simp only [Function.update_self,(he _).row_eq,(hf _).col_eq]
  exact expect_mono _ fun z =>
    h ι κ ψ (row i M z) (col i N z)
      (fun x u => row i (e u) z x) (fun y v => col i (f v) z y)
      (fun _ _ => ep _ _) (fun _ _ => fp _ _) (fun _ => et _) (fun _ => ft _)

end

/-! The same arbitrary signed payment
is propagated through each of the opposite-side erasures. -/
section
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

end

/-! The accepting comparison at the
inspected positions is a tuple equality. Group by that tuple and the
one fresh answer, preserving the entire linear payment. -/
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

/-- The tangent to -2 x log x at p, evaluated at m. -/
def budget (p m : ℝ) := 2*(p-(Real.log p+1)*m)

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {K : Type} [Fintype K]

variable [Nonempty X] [Nonempty Y] {G : Game X Y A B} {k : X → Y → A → B → ℝ} {t : ℝ}

/-- Entropy costs summed against any complete, common label measurement. -/
theorem UnitCost.matching (hw : UnitCost G k t) (ht : G.total ≠ 0) (hn : 0 ≤ t)
    (ψ : ι × κ → ℂ) (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)
    (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n)) (hl : l.Nodup)
    (e : K → Fin n → A → Sample n X Y → Op ι) (f : K → Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, ∀ c, LeftAt i (M c)) (hR : ∀ i ∈ l, ∀ c, RightAt i (N c))
    (mp : ∀ c z, 0 ≤ M c z) (np : ∀ c z, 0 ≤ N c z)
    (hM : ∀ z, ∑ c, M c z = 1) (hN : ∀ z, ∑ c, N c z = 1)
    (he : ∀ i ∈ l, ∀ c j u, LeftAt i (e c j u)) (hf : ∀ i ∈ l, ∀ c j v, RightAt i (f c j v))
    (ep : ∀ c j u z, 0 ≤ e c j u z) (fp : ∀ c j v z, 0 ≤ f c j v z)
    (et : ∀ c j z, ∑ u, e c j u z = M c z) (ft : ∀ c j z, ∑ v, f c j v z = N c z)
    {p m : ℝ} (hp : 0 < p) (hm : ∑ c, joint (copies n G) ψ (M c) (N c) = m) :
    (∑ i ∈ l.toFinset, ∑ c, valueAt G k ψ i (e c i) (f c i)) ≤ t * budget p m := by
  have h := sum_le_sum (s := univ) fun c _ =>
    hw.telescope ht ψ l hl (M c) (N c) (e c) (f c)
      (fun i hi => hL i hi c) (fun i hi => hR i hi c)
      (fun i hi => he i hi c) (fun i hi => hf i hi c) (ep c) (fp c) (et c) (ft c)
  rw [sum_comm (t := l.toFinset),← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (flag_budget (G := copies n G) ψ M N (fun _ => ht) hψ l hL hR mp np hM hN hp hm) hn)

end MIPStar.GapFormal.ScalePrice
