module

public import Connes.CrownRing

@[expose] public section
/-! The weighted rotation and its invariant filtration. The weight vector
is (2,0,1) and the Laurent translations are in lattice units. -/
namespace MIPStar.ConnesCrown

open ConnesModel ConnesSeven

def up : Z := (1,0,0)
def back : Z := (-2,0,0)

theorem trn_twice (u v : Z) (f : Poly) : trn u (trn v f) = trn (u+v) f :=
  DFunLike.congr_fun (trn_comp u v) f

theorem trn_zero (f : Poly) : trn 0 f = f := by
  funext n
  simp [trn_apply]

/-- Rotate the components with degree corrections +1, -2, +1. -/
def turn (v : Col) : Col := (trn up v.2.2, trn back v.1, trn up v.2.1)

theorem turn3 (v : Col) : turn (turn (turn v)) = v := by
  simp only [turn, trn_twice, show up+(up+back) = 0 by decide,
    show back+(up+up) = 0 by decide, show up+(back+up) = 0 by decide, trn_zero]

/-- Weighted cyclic rotation of order three. -/
def pace : Aut where
  toFun := turn
  invFun v := turn (turn v)
  left_inv := turn3
  right_inv := turn3
  map_add' _ _ := rfl

theorem pace_apply (v : Col) : pace v = turn v := rfl

theorem pace3 : pace ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  exact AddEquiv.ext turn3

theorem pace_a : ad pace a0 = b0 := by
  rw [ad, mul_inv_eq_iff_eq_mul]
  apply AddEquiv.ext
  intro v
  simp only [a0, b0, AutComposition.mul_apply, pace_apply, turn, E_apply, row, trn_zero, map_add]

theorem pace_b : ad pace b0 = c0 := by
  rw [ad, mul_inv_eq_iff_eq_mul]
  apply AddEquiv.ext
  intro v
  simp only [b0, c0, AutComposition.mul_apply, pace_apply, turn, E_apply, row, trn_zero,
    map_add, trn_twice, show x1+back = up by decide]

/-- Total exponent degree. -/
def deg (x : Z) := x.1 + x.2.1 + x.2.2

theorem deg_sub (v w : Z) : deg (v-w) = deg v - deg w := by
  simp only [deg, Prod.fst_sub, Prod.snd_sub]
  abel

def high (i : ℤ) (f : Poly) : Prop := ∀ x : Z, deg x < i → f x = 0

/-- The distinguished label of the lamp. -/
def protectedCol (v : Col) := high 2 v.1 ∧ high 0 v.2.1 ∧ high 1 v.2.2

theorem high_add {i j : ℤ} (w : Z) (h : i ≤ j + deg w) {f g : Poly}
    (hg : high j g) : high i (f + trn w g) ↔ high i f := by
  have e (x : Z) (hx : deg x < i) : (f + trn w g) x = f x := by
    have hy : deg (x-w) < j := by rw [deg_sub]; omega
    rw [Pi.add_apply, trn_apply, hg _ hy, add_zero]
  exact ⟨fun u x hx => (e x hx).symm.trans (u x hx),
    fun u x hx => (e x hx).trans (u x hx)⟩

theorem high_move {i j : ℤ} (w : Z) (h : i = j + deg w) (f : Poly) :
    high i (trn w f) ↔ high j f := by
  constructor
  · intro e x hx
    have hy : deg (x+w) < i := by
      have h1 := deg_sub (x+w) w
      rw [add_sub_cancel_right] at h1
      omega
    have h2 := e _ hy
    rwa [trn_apply, add_sub_cancel_right] at h2
  · intro e x hx
    exact e (x-w) (by rw [deg_sub]; omega)

theorem keep_pace (v : Col) : protectedCol (pace v) ↔ protectedCol v := by
  rw [pace_apply, protectedCol, turn, high_move (i := 2) (j := 1) up (by decide),
    high_move (i := 0) (j := 2) back (by decide), high_move (i := 1) (j := 0) up (by decide)]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem keep_a (v : Col) : protectedCol (a0 v) ↔ protectedCol v := by
  change (high 2 v.1 ∧ high 0 (v.2.1 + trn 0 v.2.2) ∧ high 1 v.2.2) ↔ _
  constructor
  · rintro ⟨h,k,u⟩
    exact ⟨h,(high_add 0 (by decide) u).mp k,u⟩
  · rintro ⟨h,k,u⟩
    exact ⟨h,(high_add 0 (by decide) u).mpr k,u⟩

theorem high_spin (i : ℤ) (f : Poly) : high i (act spin f) ↔ high i f := by
  have e (z : Z) : deg (spin z) = deg z := by
    change z.2.2 + z.1 + z.2.1 = z.1 + z.2.1 + z.2.2
    abel
  constructor
  · intro h z hz
    have hh := h (spin z) (by rw [e]; exact hz)
    rwa [act, AutComposition.inv_apply_self] at hh
  · intro h z hz
    exact h (spin⁻¹ z) (by rw [← e, AutComposition.apply_inv_self]; exact hz)

theorem keep_r (v : Col) : protectedCol (r0 v) ↔ protectedCol v := by
  simp only [r0, subst19_apply, protectedCol, change, high_spin]

/-- A single coefficient at exponent zero in the middle component. -/
def probe19 : Col := (0, fun n => if n = 0 then 1 else 0, 0)

theorem protected_probe : protectedCol probe19 := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro z hz
  have h : z ≠ 0 := by rintro rfl; exact (lt_irrefl 0 hz)
  exact ite_eq_right h

/-- Conjugating the marked root by the inverse shear moves the lamp label. -/
theorem probe_change : ¬ protectedCol (ad t0⁻¹ (ad r0 c0) probe19) := by
  rw [rotate_c, t0, ← map_inv, conjugate]
  intro h
  have ht : deg ((sigma .r12)⁻¹ x2) < 2 := by decide
  have e := h.1 _ ht
  change ((0 : Poly) + trn ((sigma .r12)⁻¹ x2) probe19.2.1) ((sigma .r12)⁻¹ x2) = 0 at e
  rw [zero_add, trn_apply, sub_self] at e
  exact (by decide : (1 : ZMod 19) ≠ 0) (show (1 : ZMod 19) = 0 from e)

#print axioms pace_a
#print axioms pace_b
#print axioms keep_pace
#print axioms probe_change

end MIPStar.ConnesCrown
