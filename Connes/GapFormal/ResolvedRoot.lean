import Connes.GapFormal.PackedOperator

/-! Dinur/paper/costpacked.tex. Resolve along the successful decoder
outcomes before testing for a root. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {G A Z P : Type} [Fintype G] [Fintype Z] [DecidableEq ι]
  (K : Projectors G ι) {μ : Draw Z} {δ : ℝ}

/-- Selecting a subset of projective outcomes gives an orthogonal projection (sec:packed). -/
lemma choose_orth (q : G → Bool) : Orth (BridgeWalsh.select K q) :=
  ⟨select_star K q,select_proj K q⟩

/-- Compute selected energy by summing the energies of its chosen outcomes (sec:packed). -/
theorem resolve_selected (Y : Matrix κ ι ℂ) (q : G → Bool) :
    sqF (Y*BridgeWalsh.select K q) =
    ∑ u, if q u then sqF (Y*K.E u) else 0 := by
  rw [← resolve_r K (Y*BridgeWalsh.select K q)]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_assoc,select_apply]
  split <;> simp [sqF,dot,tr]

omit [DecidableEq ι] in
/-- Bound a conditional hit by its probability times the enabling event's weight (sec:packed). -/
lemma conditional_hit {a : Bool} {b : Z → Bool}
    (hab : ∀ z, b z → a) (h : a → μ.E (fun z => if b z then 1 else 0) ≤ δ)
    {v : ℝ} (hv : 0 ≤ v) :
    μ.E (fun z => if b z then v else 0) ≤ δ*(if a then v else 0) := by
  by_cases ha : a
  · rw [if_pos ha]
    have he := mul_le_mul_of_nonneg_right (h ha) hv
    rw [← μ.scale'] at he
    simpa only [ite_mul,one_mul,zero_mul] using he
  · simp only [if_neg ha,if_neg (mt (hab _) ha),μ.const,mul_zero,le_refl]

/-- The success test and the decoder measurement are both fixed before drawing the challenge. The
root event refines success (sec:packed). -/
theorem selected_root (f : Z → P → A) (b : Z → A → G → Bool)
    (a : P → G → Bool) (sub : ∀ i w z, b z (f z i) w → a i w)
    (h : ∀ i w, a i w → μ.E (fun z => if b z (f z i) w then 1 else 0) ≤ δ) :
    OneHit μ f (fun z j => BridgeWalsh.select K (b z j))
      (fun i => BridgeWalsh.select K (a i)) δ := by
  intro i τ _ Y
  simp only [resolve_selected,μ.sum,Finset.mul_sum]
  exact sum_le_sum fun w _ => conditional_hit (sub i w) (h i w) (sqF_nn _)

#print axioms resolve_selected
#print axioms selected_root
end MIPStar.GapFormal.HS
