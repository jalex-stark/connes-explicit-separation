import Connes.Phase3Gap.ExactSector

/-! On a chosen sign sector, a letter may invert the sector generator.
In that case the transport on the other side acquires one inverse.
The price of the involution relation is not needed for this transport. -/
namespace MIPStar.Connes.Phase3Gap.Opposite
open BlockBias Square Crest AltPort Matrix ExactSector
noncomputable section
variable {d k : ℕ} {T : Rect d k} {η : ℝ} {V : U d} {W : U k}
set_option maxHeartbeats 2000000

theorem exchange {a b : ℝ} {u x : U d} {y : U k}
    (h : Step a T T (u⁻¹*x) y) (g : AtVec T b (x*u) (u⁻¹*x)) :
    Step (b+a+a) (T+L u T) (T+L u T) x y := by
  have q := Square.Close.L h u
  rw [← L_mul,mul_inv_cancel_left,LR] at q
  have z := Square.Close.trans g h
  rw [L_mul] at z
  have f := z.add q
  rw [add_comm (L x (L u T)) (L x T)] at f
  rw [Step,L,R,Matrix.mul_add,Matrix.add_mul]
  exact f

theorem select {i j : ℕ} (h : 0 ≤ η) (n : 499/1000 ≤ size T)
    (m : Moves T η i V W) (p : Bound T η j (V*V) 1) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ {a b : ℕ} (x : U d) (y : U k), Moves T η a x y →
        Bound T η b (x*V) (V*x) → Moves S η (bump (a+(b+a))) x y) ∧
      (∀ {a b : ℕ} (x : U d) (y : U k), Moves T η a x y →
        Bound T η b (x*V) (V⁻¹*x) → ∃ y', Moves S η (bump (b+2*(i+a))) x y') ∧
      (∀ {a : ℕ} (x y : U d), Bound T η a x y → Bound S η (bump (a+(a+2*i))) x y) ∧
      (Bound S η (bump j) V 1 ∨ Bound S η (bump j) V (-1)) := by
  obtain ⟨u,e,f⟩ := choose_sign T V n
  let Z := T + L u T
  have w : 50/71 ≤ size Z := f
  have t : 0 < size Z := by linarith only [w]
  let c : ℂ := ((size Z)⁻¹ : ℝ)
  have k : ‖c‖ = (size Z)⁻¹ := by
    rw [show c = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr t)]
  have l : ‖c‖ ≤ 71/50 := by
    rw [k, inv_le_iff_one_le_mul₀ t]
    linarith only [w]
  refine ⟨c • Z,?_,?_,?_,?_,?_⟩
  · rw [size,rectHSNorm_smul,k]
    exact inv_mul_cancel₀ t.ne'
  · intro a b x y g z
    have q : AtVec T (b*η) (x*u) (u*x) := by
      rcases e with rfl|rfl
      · exact z
      · rw [AtVec,L_mul,L_mul,L_neg,L_neg,L,Matrix.mul_neg]
        rw [Bound,AtVec,L_mul,L_mul] at z
        exact Square.Close.neg z
    exact ((slide g q).scale c).mono
      (scaled h c l (a+(b+a)) (by push_cast; exact le_of_eq (by ring)))
  · intro a b x y g t'
    obtain ⟨z,mz⟩ : ∃ z, Step (i*η) T T u z := by
      rcases e with rfl|rfl
      · exact ⟨W,m⟩
      · refine ⟨-W,?_⟩
        rw [Step,L_neg,R_neg]
        exact Square.Close.neg m
    have q : AtVec T (b*η) (x*u) (u⁻¹*x) := by
      rcases e with rfl|rfl
      · exact t'
      · rw [Square.inv_neg,AtVec,L_mul,L_mul,L_neg,L_neg,L,Matrix.mul_neg]
        rw [Bound,AtVec,L_mul,L_mul] at t'
        exact Square.Close.neg t'
    refine ⟨z⁻¹*y, ?_⟩
    have f := Step.comp (Step.inv mz) g
    exact ((exchange f q).scale c).mono
      (scaled h c l (b+2*(i+a)) (by push_cast; exact le_of_eq (by ring)))
  · intro a x y g
    obtain ⟨z,mz⟩ : ∃ z, Step (i*η) T T u z := by
      rcases e with rfl|rfl
      · exact ⟨W,m⟩
      · refine ⟨-W,?_⟩
        rw [Step,L_neg,R_neg]
        exact Square.Close.neg m
    exact ((retain g mz).scale c).mono
      (scaled h c l (a+(a+2*i)) (by push_cast; exact le_of_eq (by ring)))
  · have v : AtVec T (j*η) (u*u) 1 := by
      rcases e with rfl|rfl
      · exact p
      · rw [AtVec,L_mul,L_neg,L_neg,L,Matrix.mul_neg,neg_neg]
        rwa [Bound,AtVec,L_mul] at p
    have y := ((eigen v).scale c).mono (scaled h c l j le_rfl)
    change AtVec (c • Z) (bump j * η) u 1 at y
    rcases e with he|he
    · exact Or.inl (he ▸ y)
    · right
      rw [he] at y
      have b := y.neg
      rw [neg_neg] at b
      exact b

#print axioms exchange
#print axioms select
end
end MIPStar.Connes.Phase3Gap.Opposite
