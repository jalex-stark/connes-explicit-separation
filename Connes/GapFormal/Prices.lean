import Connes.GapFormal.Losing

/-! Dinur/paper/costmoving.tex, eq:mixroot and preceding information
price. Return to the actual charged binary verifier on the chosen center. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
open scoped ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000

variable {J : Type} {price : J → Penalty} {x y T s t k c : ℝ}

/-- One of the requested image prices covers the two costs. The weights of the two displacements
may be rounded upwards independently (eq:mixroot). -/
def Funds (price : J → Penalty) (x y T : ℝ) : Prop :=
  ∃ i, x ≤ (price i).b ∧ (price i).a ≤ T ∧ 0 ≤ y ∧ (price i).fee*y ≤ 1

/-- Apply an available price to the full and projected costs (eq:mixroot). -/
lemma Funds.use {d i D : ℝ} (h : Funds price x y T) (b : Cost price d i D) (hd : 0 ≤ d) :
    x*d+y*i ≤ T*D := by
  obtain ⟨j,hx,ht,hy,hf⟩ := h
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hx hd) _).trans
    ((b.joint j y hy hf).trans (mul_le_mul_of_nonneg_right ht (hd.trans b.full)))

/-- Facts needed for the price of a conditional law with correlation s (eq:mixroot). -/
structure Rate (price : J → Penalty) (t k c s T : ℝ) : Prop where
  sPos : 0 < s
  sSmall : s ≤ 1/32
  tPos : 1 < t
  kPos : 0 ≤ k
  kLe : k ≤ t
  cPos : 0 ≤ c
  scalar : Scalar t k c
  cost : Funds price (H t k c s) (t-k) T

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}

/-- A convenient curried expectation under a joint draw (eq:mixroot). -/
def E₂ (μ : Draw (X × Y)) (f : X → Y → ℝ) := μ.E fun z => f z.1 z.2

/-- Pay for the average weighted change using the mean entropy charge (eq:mixroot). -/
lemma pay (h : Rate price t k c s T) (p : Draw X) (q : Draw Y) (μ : Draw (X × Y)) :
    let L := left S p
    let R := right S q
    H t k c s*d L R μ S.z+(t-k)*dIn L R μ S.z ≤ T*E₂ μ S.D := by
  simp only [d,dIn,E₂,← μ.scale,← μ.add]
  apply μ.mono
  intro z
  rw [inside,product_eq]
  exact h.cost.use (S.cost z.1 z.2) (add_nonneg (sq_nonnegative _) (sq_nonnegative _))

/-- Both conditional laws use the same measurements. Only the center is allowed to depend on the
law and on the chosen slope (eq:mixroot). -/
theorem Rate.apply (h : Rate price t k c s T) (w : Coupled p q μ s) :
    ∃ C, E₂ μ (rejectAt S C) ≤ (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D ∧
      ∀ ξ, N₂ (C-ξ) ≤ (1+c)*p.variation q S.u S.v ξ := by
  obtain ⟨C,hC,hξ⟩ := motion S w h.sPos h.sSmall h.tPos.le h.kPos h.kLe h.cPos h.scalar
  refine ⟨C,?_,hξ⟩
  have e := μ.mono fun z => loss_change S z.1 z.2 h.tPos C
  rw [μ.add,μ.scale] at e
  have h' := hC.trans (pay S h p q μ)
  simp only [bill,product_eq] at h'
  exact e.trans (add_le_add_right h' _)

/-- With zero displacement the P-only bound holds at the ordinary midpoint (eq:mixroot). -/
theorem Rate.fixed (h : Rate price t k 0 s T) (w : Coupled p q μ s) :
    E₂ μ (rejectAt S (p.center q S.u S.v)) ≤
      (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D := by
  let L := left S p
  let R := right S q
  obtain ⟨a,b,V,ha,hb,hV⟩ := local_feasible (p := p) (q := q) S h.sPos h.scalar
  have hc : V = center L R := by
    have e := hV.2
    rw [zero_mul] at e
    change N₂ (V-center L R) ≤ 0 at e
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
      ((dot_sq _).trans (by rw [le_antisymm e (sq_nonnegative _)]; simp)))
  have f (x y) : joint L R x y *ᵥ S.z x y = S.z x y := by
    rw [product_eq]
    exact S.fix_z ..
  have he := (opposite S p q).motion w f h.sPos h.sSmall h.tPos.le h.kPos h.kLe h.cPos ha hb hV
  have h' := he.1.trans (pay S h p q μ)
  rw [hc] at h'
  simp only [bill,product_eq] at h'
  have e := μ.mono fun z => loss_change S z.1 z.2 h.tPos (center L R)
  rw [μ.add,μ.scale] at e
  exact e.trans (add_le_add_right h' _)

#print axioms Funds.use
#print axioms Rate.apply
#print axioms Rate.fixed
end MIPStar.GapFormal.Moving
