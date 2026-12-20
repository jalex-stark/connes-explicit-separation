import Connes.GapFormal.CrossError

/-! Dinur/paper/costmoving.tex, eq:moving. The exterior error on the common
vector uses two positive commuting complements. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1200000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s : ℝ}
  {L : Family p ι} {R : Family q ι}

/-- The complement of an orthogonal projection is an orthogonal projection (eq:moving). -/
lemma orth_complement {P : Op ι} (h : Orth P) : Orth (1-P) where
  star := by rw [conjTranspose_sub,conjTranspose_one,h.star]
  sq := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,h.sq,sub_self,sub_zero]

/-- Exterior components on the same vector pair nonnegatively (eq:moving). -/
lemma Opposite.both_out (h : Opposite L R) (x : X) (y : Y) (C : ι → ℂ) :
    0 ≤ ip (L.outside C x) (R.outside C y) := by
  have e : (1-L.P x)*(1-R.P y) = (1-R.P y)*(1-L.P x) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,h x y]
    abel
  have h₁ := orth_complement (L.orth x)
  have h₂ := orth_complement (R.orth y)
  have he := (h₁.joint h₂ e).energy C
  rw [← mulVec_mulVec,← h₁.star,← ip_adj,h₁.star,sub_mulVec,sub_mulVec,
    one_mulVec] at he
  simp only [sub_mulVec,one_mulVec] at he
  exact (sq_nonnegative _).trans_eq he

/-- The mean exterior components also pair nonnegatively (eq:moving). -/
lemma Opposite.means_out (h : Opposite L R) (C : ι → ℂ) :
    0 ≤ ip (C-L.M *ᵥ C) (C-R.M *ᵥ C) := by
  rw [← L.mean_outside,← R.mean_outside,p.ip_mean]
  apply p.nn
  intro x
  rw [q.mean_ip]
  exact q.nn fun y => h.both_out x y C

/-- Bound the change in the paired projected means under simultaneous smoothing (eq:moving). -/
lemma Opposite.shift_product (h : Opposite L R) (hs : 0 ≤ s) (hu : s ≤ 1)
    (C : ι → ℂ) :
    ip (smooth s L.M *ᵥ C) (smooth s R.M *ᵥ C) ≤
      ip (L.M *ᵥ C) (R.M *ᵥ C) + s*(p.spread L.U C+q.spread R.U C) := by
  obtain ⟨hr,hr'⟩ := coeff_bounds hs
  have he : 0 ≤ 2*coefficient s - coefficient s^2 := by
    linarith only [hr,pow_two (coefficient s),
      mul_le_of_le_one_right hr (hr'.trans hu)]
  have h₁ := mul_nonneg he (h.means_out C)
  have h₂ := mul_le_mul hr' (add_le_add (L.external_le C) (R.external_le C))
    (add_nonneg (L.outside_nn C) (R.outside_nn C)) hs
  simp only [smooth_action _ hs,ip_add_l,ip_add_r,ip_smul_l,ip_smul_r,
    ip_sub_l,ip_sub_r,ip_sym (L.M *ᵥ C) C] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- The mean of the squared exterior norm is expressed as the full norm minus the joint inner
product (eq:moving). -/
theorem Opposite.outside_error (h : Opposite L R) (w : Coupled p q μ s)
    (hs : 0 ≤ s) (hu : s ≤ 1) (C : ι → ℂ) :
    μ.E (fun z => N₂ C - ip (L.applied C z.1) (R.applied C z.2)) ≤
      N₂ C - ip (smooth s L.M *ᵥ C) (smooth s R.M *ᵥ C) +
        3/2*s*(p.spread L.U C+q.spread R.U C) := by
  have h₁ := w.ip_lower (L.applied C) (R.applied C)
  rw [L.mean_applied,R.mean_applied] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add
    ((L.var_applied_le C).trans (L.external_le C))
    ((R.var_applied_le C).trans (R.external_le C))) hs
  rw [μ.sub,μ.const]
  linarith only [h₁,h₂,h.shift_product hs hu C]

#print axioms Opposite.means_out
#print axioms Opposite.outside_error
end MIPStar.GapFormal.Moving
