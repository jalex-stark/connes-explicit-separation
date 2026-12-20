import Connes.GapFormal.Balanced

/-! Dinur/paper/costweighted.tex eq:bothC. Bessel inequality in the
space of centered hash outcomes for the opposite batch projections. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (p : Draw A) (k : A → FunctionSet F)
  (V : A → Projectors Seven ι) (m : Masks F)
  (law : ∀ f, p.E (fun x => f (k x)) = m.random.E f)

/-- Average the centered outcome matching a letter and normalize (eq:bothC). -/
def Rj (a : F) := (1-chi)⁻¹ • mix p.w fun x => centered (V x) (k x a)

omit [Fintype F] in
/-- The normalized centered readout is Hermitian (eq:bothC). -/
lemma Rj_star (a : F) : (Rj p k V a)ᴴ = Rj p k V a := by
  simp only [Rj,mix,centered,conjTranspose_smul,star_trivial,conjTranspose_sum,
    conjTranspose_sub,conjTranspose_one,(HS.orth _ _).star]

variable (u : ι → ℂ) (v : F → ι → ℂ)

/-- Compare a centered cross term with the two sums of squares (eq:bothC). -/
lemma local_cost (j : FunctionSet F) (D : Projectors Seven ι) :
    2*(∑ a, ip (v a) (centered D (j a) *ᵥ u)) ≤
    ((∑ d, N₂ (gather j v d)) - chi*N₂ (∑ a, v a)) + (1-chi)*N₂ u := by
  have h : 0 ≤ ∑ d, N₂ ((gather j v d - chi • ∑ a, v a) - centered D d *ᵥ u) :=
    sum_nonneg fun _ _ => sq_nonnegative _
  have hc := center_cost (gather j v)
  rw [gather_all] at hc
  simp_rw [sq_sub (gather j v _ - _) (centered D _ *ᵥ u)] at h
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hc,ctr_cost,
    cross_gather v j _ (ctr_zero u D)] at h
  exact sub_nonneg.mp h

omit [Fintype F] in
/-- Express the averaged cross term through the normalized readout (eq:bothC). -/
lemma cross_j (a : F) :
    p.E (fun x => ip (v a) (centered (V x) (k x a) *ᵥ u)) =
    (1-chi)*ip (v a) (Rj p k V a *ᵥ u) := by
  rw [Rj,smul_mulVec,ip_smul_r,m_ip,← mul_assoc,mul_inv_cancel₀,one_mul]
  norm_num [chi]

include law in
omit [DecidableEq ι] in
/-- Evaluate the second moment of sums grouped by a random hash (eq:bothC). -/
lemma centered_moment :
    p.E (fun x => ∑ d, N₂ (gather (k x) v d)) =
    (1-chi)*(∑ a, N₂ (v a)) + chi*N₂ (∑ a, v a) := by
  rw [law (fun j => ∑ d, N₂ (gather j v d))]
  simp only [Masks.random,Draw.bind_E,Leakage.second,Draw.const]

include law in
/-- Bound the sum of the normalized readout energies by the input energy (eq:bothC). -/
theorem bessel :
    ∑ a, N₂ (Rj p k V a *ᵥ u) ≤ N₂ u := by
  let w (a : F) := Rj p k V a *ᵥ u
  have e := p.mono fun x => local_cost u w (k x) (V x)
  rw [p.scale,p.sum,p.add,p.sub,p.const,p.const,centered_moment p k m law w] at e
  simp only [cross_j p k V u w] at e
  simp only [w,ip_self,← Finset.mul_sum] at e
  norm_num only [chi] at e
  linarith only [e]

#print axioms local_cost
#print axioms bessel
end Channel
end MIPStar.GapFormal.ScalePrice
