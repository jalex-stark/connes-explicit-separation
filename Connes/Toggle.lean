module

public import Connes.ShearModel

@[expose] public section
/-! A concrete violation of the normalization test. One bit records
membership in a half-space support subspace. This avoids a double or
an HNN extension for the direct group obstruction. -/
namespace MIPStar.ConnesModel

open ConnesRel Equiv
open scoped Classical
noncomputable section

/-- No coefficient with a negative first exponent. -/
def Supported (f : Coeff) : Prop := ∀ n : Z, n.1 < 0 → f n = 0

/-- All three components have half-space support. -/
def Good (v : V) : Prop := Supported v.1 ∧ Supported v.2.1 ∧ Supported v.2.2

theorem supp_add {f g : Coeff} {d : Z} (hd : 0 ≤ d.1) (hf : Supported f)
    (hg : Supported g) : Supported (f + sh d g) := by
  intro n hn
  have hn' : (n-d).1 < 0 := sub_neg.mpr (lt_of_lt_of_le hn hd)
  simp only [Pi.add_apply, sh_apply, hf n hn, hg _ hn', zero_add]

theorem supp_rev {f g : Coeff} {d : Z} (hd : 0 ≤ d.1) (hf : Supported f)
    (hg : Supported g) : Supported (f + (-sh d) g) := by
  intro n hn
  have hn' : (n-d).1 < 0 := sub_neg.mpr (lt_of_lt_of_le hn hd)
  simp only [Pi.add_apply, AddMonoidHom.neg_apply, Pi.neg_apply, sh_apply, hf n hn,
    hg _ hn', neg_zero, zero_add]

theorem good_iff (r : Pair) (d : Z) (hd : 0 ≤ d.1) (v : V) :
    Good (E r (sh d) v) ↔ Good v := by
  have back (w : V) : Good w → Good ((E r (sh d))⁻¹ w) := by
    rintro ⟨h, k, l⟩
    cases r <;> simp only [E_inv, row, Good] <;>
      exact ⟨by first | assumption | apply supp_rev hd <;> assumption,
        by first | assumption | apply supp_rev hd <;> assumption,
        by first | assumption | apply supp_rev hd <;> assumption⟩
  constructor
  · intro h
    simpa only [AutComposition.inv_apply_self] using back _ h
  · rintro ⟨h, k, l⟩
    cases r <;> simp only [E_apply, row, Good] <;>
      exact ⟨by first | assumption | apply supp_add hd <;> assumption,
        by first | assumption | apply supp_add hd <;> assumption,
        by first | assumption | apply supp_add hd <;> assumption⟩

/-- The ambient set for the permutation model. -/
abbrev SpaceBit := V × Bool

/-- Extend a linear action by fixing a bit. -/
def wide : AddAut V →* Perm SpaceBit where
  toFun e := Equiv.prodCongr e.toEquiv (Equiv.refl Bool)
  map_mul' _ _ := rfl
  map_one' := rfl

theorem wide_apply (e : AddAut V) (v : V) (b : Bool) :
    wide e (v,b) = (e v,b) := rfl

theorem wide_injective : Function.Injective wide := by
  intro e f h
  apply AddEquiv.ext
  intro v
  exact congrArg (fun t : Perm SpaceBit => (t (v,true)).1) h

/-- Flip the bit just on the half-space subspace. -/
def flip (q : SpaceBit) : SpaceBit := (q.1, if Good q.1 then !q.2 else q.2)

theorem flip_twice : Function.Involutive flip := by
  rintro ⟨v, b⟩
  by_cases h : Good v <;> simp [flip, h]

/-- The extra group element b. -/
def toggle : Perm SpaceBit := ⟨flip, flip, flip_twice, flip_twice⟩

theorem toggle_comm (r : Pair) (i : L) (hi : 0 ≤ (idx i).1) :
    MulAut.conj toggle (wide (x r i)) = wide (x r i) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  apply Equiv.ext
  rintro ⟨v,b⟩
  change flip (wide (x r i) (v,b)) = wide (x r i) (flip (v,b))
  simp only [wide_apply, flip, x, good_iff r _ hi]

/-- The bit test centralizes all required nonnegative shifts. -/
theorem central : Centralizes (fun r => wide ∘ x r) toggle :=
  fun r => ⟨toggle_comm r _ (by decide), toggle_comm r _ (by decide),
    toggle_comm r _ (by decide), toggle_comm r _ (by decide)⟩

/-- The conjugated shift moves one component across the boundary. -/
def bad : Z := (-1,1,0)

theorem bad_conj : MulAut.conj (s .r12)⁻¹ (x .r12 .v) = E .r12 (sh bad) := by
  rw [s, ← map_inv, x, conj_sh]
  rfl

/-- A vector supported just at the origin of the second component. -/
def probe : V := (0, fun n => if n = 0 then 1 else 0, 0)

theorem good_probe : Good probe := by
  have h : Supported 0 := fun _ _ => rfl
  refine ⟨h, ?_, h⟩
  intro n hn
  have ne : n ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ hn
  exact ite_eq_right ne

theorem bad_probe : ¬ Good (E .r12 (sh bad) probe) := by
  intro h
  have e := h.1 bad (by decide)
  simp [E_apply, row, probe, sh_apply] at e
  exact (by decide : (1 : ZMod 5) ≠ 0) e

theorem fail_comm : wide (E .r12 (sh bad)) * toggle ≠ toggle * wide (E .r12 (sh bad)) := by
  intro e
  have h := congrArg (fun t : Perm SpaceBit => (t (probe,false)).2) e
  change (wide (E .r12 (sh bad)) (flip (probe,false))).2 =
    (flip (wide (E .r12 (sh bad)) (probe,false))).2 at h
  simp only [flip, wide_apply, ite_eq_left good_probe, ite_eq_right bad_probe] at h
  contradiction

/-- The precise obstruction word survives in the permutation representation. -/
theorem survives :
    cm (wide (x .r12 .v)) (MulAut.conj (wide (s .r12)) toggle) ≠ 1 := by
  intro h
  have e := (comm_iff _ _).mp h
  have e' := congrArg (MulAut.conj (wide (s .r12))⁻¹) e
  have hb (t : Perm SpaceBit) : MulAut.conj t⁻¹ (MulAut.conj t toggle) = toggle := by
    simp [MulAut.conj_apply, mul_assoc]
  have hx : MulAut.conj (wide (s .r12))⁻¹ (wide (x .r12 .v)) =
      wide (E .r12 (sh bad)) := by
    simpa only [MulAut.conj_apply, map_mul, map_inv] using congrArg wide bad_conj
  rw [map_mul, map_mul, hb, hx] at e'
  exact fail_comm e'

/-- The implication exhibited by all matrix ultraproducts in the cited
rigidity theorem fails in this explicit permutation group. -/
theorem violation : ¬ Normalization (Perm SpaceBit) :=
  fun h => survives (h _ _ _ ((presentation_map wide wide_injective x s).mpr model) central)

#print axioms central
#print axioms survives
#print axioms violation

end
end MIPStar.ConnesModel
