module

public import Connes.Block.Global

@[expose] public section
/-! Inserting and removing central signs by contraction-valued approximation.
The reverse estimate is pointwise after a single favorable choice of signs. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound ConnesDrift Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} {r η : ℝ}

/-- Replacing a conjugator by a nearby contraction costs at most twice the distance. -/
theorem conjugator {x y a : M d} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    (he : 0 ≤ η) (h : q (x-y) ≤ η^2) :
    q (conjBy x a - conjBy y a) ≤ (2*η)^2 := by
  rw [two_mul,conjBy_apply,conjBy_apply]
  apply q_triangle (y := y*a*xᴴ) he he
  · rw [← sub_mul,← sub_mul]
    exact (q_mul_right _ (hadj hx)).trans ((q_mul_right _ ha).trans h)
  · rw [← mul_sub,← conjTranspose_sub]
    exact (q_mul_left (hmul hy ha) _).trans ((q_adj _).trans_le h)

/-- Uniform error of the second algebra's unitaries. -/
def Near (B A : Alg d) (η : ℝ) : Prop :=
  ∀ v ∈ unitsOf B, ∃ a ∈ A, q (v-a) ≤ η^2

theorem Near.error (h : Near B A η) {w : M d} (hw : w ∈ unitsOf B) :
    q (w-E A w) ≤ η^2 := by
  obtain ⟨a,ha,hq⟩ := h w hw
  exact (E_best A ha w).trans hq

theorem Near.conj (h : Near B A η) (he : 0 ≤ η)
    {w x : M d} (hw : w ∈ unitsOf B) (hx : x ∈ A) (hn : ‖x‖ ≤ 1) :
    ∃ b ∈ A, ‖b‖ ≤ 1 ∧ q (conjBy w x - b) ≤ (2*η)^2 := by
  have ht := E_contract A (unit_norm hw.2)
  exact ⟨conjBy (E A w) x,conjBy_mem (E_mem A _) hx,conjBy_norm ht hn,
    conjugator (unit_norm hw.2) ht hn he (h.error hw)⟩

variable (Q : Resolution B) (F : Frame A)

theorem signed_B (h : Near B A η) (he : 0 ≤ η) {v : M d} (hv : v ∈ unitsOf B) :
    SignedBound Q F v (2*η) := by
  refine ⟨preserves_unit Q hv,fun s => F.D_le ?_⟩
  intro x hx
  obtain ⟨b,hb,_,hq⟩ := h.conj he (units_mul hv (signed_unit Q s)) hx.1 (unit_norm hx.2)
  exact (err_best hb _ _).trans hq

theorem signed_U (h : Near B A η) (hr : 0 ≤ r) (he : 0 ≤ η) {v : M d}
    (hv : v ∈ unitary (M d)) (hc : ∀ b ∈ B, v * b = b * v)
    (hA : ∀ a ∈ A, ‖a‖ ≤ 1 → ∃ b ∈ A, q (v * a * vᴴ - b) ≤ r^2) :
    SignedBound Q F v (r+2*η) := by
  refine ⟨⟨hv,fun k => hc _ (Q.mem k)⟩,fun s => F.D_le ?_⟩
  intro x hx
  obtain ⟨b,hb,hbn,hbq⟩ := h.conj he (signed_unit Q s) hx.1 (unit_norm hx.2)
  obtain ⟨a,ha,haq⟩ := hA b hb hbn
  refine (err_best ha _ _).trans ?_
  rw [conjBy_comp, add_comm]
  apply q_triangle (y := conjBy v b) (by positivity) hr _ haq
  rw [conjBy_q hv]
  exact hbq

/-- Remove a single favorable sign choice. The output remains a contraction.
This estimate also uses the nonsingular and singular cases of the polar extension. -/
theorem remove_sign (h : Near B A η) (he : 0 ≤ η) {v w : M d}
    (hv : v ∈ unitary (M d)) (hw : w ∈ unitsOf B)
    {t : ℝ} (ht : F.D (v*w)ᴴ ≤ t) {a : M d} (ha : a ∈ A) (han : ‖a‖ ≤ 1) :
    ∃ b ∈ A, ‖b‖ ≤ 1 ∧ q (vᴴ*a*v-b) ≤ (2 * Real.sqrt t + 2*η)^2 := by
  let x := conjBy (v*w)ᴴ a
  have hu : (v*w)ᴴ ∈ unitary (M d) := unit_adj (mul_mem hv hw.2)
  have hn : ‖E A x‖ ≤ 1 := E_contract A (conjBy_norm (unit_norm hu) han)
  obtain ⟨b,hb,hbn,hq⟩ := h.conj he hw (E_mem A x) hn
  refine ⟨b,hb,hbn,?_⟩
  have e : vᴴ*a*v = conjBy w x := by
    rw [show x = _ from (rfl : x = conjBy (v*w)ᴴ a), ← conjBy_comp, conjTranspose_mul,
      ← Matrix.mul_assoc,unit_R hw.2,one_mul,conjBy_apply,conjTranspose_conjTranspose]
  rw [e]
  apply q_triangle (y := conjBy w (E A x)) (by positivity) (by positivity) _ hq
  rw [conjBy_q hw.2,mul_pow,Real.sq_sqrt ((F.D_nonneg _).trans ht)]
  have h' : q (x-E A x) ≤ 4 * F.D (v*w)ᴴ := F.err_le hu ha han
  linarith only [h',ht]

#print axioms signed_B
#print axioms signed_U
#print axioms remove_sign

end
end MIPStar.Connes.Block
