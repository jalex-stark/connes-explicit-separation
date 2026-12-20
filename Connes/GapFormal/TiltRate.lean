import Connes.GapFormal.TiltMotion

/-! Dinur/paper/costweighted.tex eq:tilt to costdirect.tex.
Keep displacement relative to the actual midpoint. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
open scoped ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000

variable {J : Type} {price : J → Penalty} {T s σ t k c : ℝ}

/-- Shifted price for one conditional law (eq:tilt). -/
structure Sharp (price : J → Penalty) (t k c s σ T : ℝ) : Prop where
  shift : Shift t s σ
  nonneg : 0 ≤ k
  disp : 0 ≤ c
  scalar : Scalar t k c
  cost : Funds price (tiltedH t k c s σ) (t-k) T

variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} (S : Exposure G price ι κ)
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)}

/-- Apply the improved motion rate to the full and projected displacement charges (eq:tilt). -/
lemma Sharp.payment (h : Sharp price t k c s σ T) (p : Draw X) (q : Draw Y) (μ : Draw (X × Y)) :
    let L := left S p
    let R := right S q
    tiltedH t k c s σ*d L R μ S.z+(t-k)*dIn L R μ S.z ≤ T*E₂ μ S.D := by
  simp only [d,dIn,E₂,← μ.scale,← μ.add]
  apply μ.mono
  intro z
  rw [inside,product_eq]
  exact h.cost.use (S.cost z.1 z.2) (add_nonneg (sq_nonnegative _) (sq_nonnegative _))

/-- Cost of the real comparison on a mixed center and its movement (eq:tilt). -/
theorem Sharp.apply (h : Sharp price t k c s σ T) (w : Coupled p q μ s) :
    ∃ C, E₂ μ (rejectAt S C) ≤ (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D ∧
      N₂ (C-p.center q S.u S.v) ≤ c*p.variation q S.u S.v (p.center q S.u S.v) := by
  obtain ⟨a,b,C,ha,hb,hV⟩ := local_feasible (p:=p) (q:=q) S h.shift.shift h.scalar
  have f (x y) : joint (left S p) (right S q) x y *ᵥ S.z x y = S.z x y := by
    rw [product_eq]
    exact S.fix_z ..
  have he := h.shift.motion (opposite S p q) w f h.nonneg h.disp ha hb hV
  refine ⟨C,?_,he.2⟩
  have e := μ.mono fun z => loss_change S z.1 z.2 h.shift.slope C
  rw [μ.add,μ.scale] at e
  have h' := he.1.trans (h.payment S p q μ)
  simp only [bill,product_eq] at h'
  exact e.trans (add_le_add_right h' _)

/-- At zero displacement the center is specified uniquely (eq:tilt). -/
theorem Sharp.fixed (h : Sharp price t k 0 s σ T) (w : Coupled p q μ s) :
    E₂ μ (rejectAt S (p.center q S.u S.v)) ≤
      (1+1/(t-1))*E₂ μ (Signal.loss S)+T*E₂ μ S.D := by
  obtain ⟨C,hC,he⟩ := h.apply S w
  rw [zero_mul] at he
  have hc : C = p.center q S.u S.v := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
    ((dot_sq _).trans (by rw [le_antisymm he (sq_nonnegative _)]; simp)))
  rwa [hc] at hC

#print axioms Sharp.apply
#print axioms Sharp.fixed
end MIPStar.GapFormal.Moving
