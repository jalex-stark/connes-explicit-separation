import Connes.Phase3Obstruction.FlintPair

/-! Use the signed short representative of each exponent in the
commuting case of OrientedWalk. Retain the initial central digit. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Oriented (Chart all)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}

def size (i : F) := min i.val (19-i.val)

theorem signed (p : Near δ (x^19) 1) (i : F) :
    ∃ u, (u=x ∨ u=x⁻¹) ∧ Near δ (x^i.val) (u^size i) := by
  by_cases hi : i.val ≤ 9
  · refine ⟨x,Or.inl rfl,?_⟩
    rw [size,min_eq_left (by omega)]
    exact (Near.refl _).mono p.pos
  refine ⟨x⁻¹,Or.inr rfl,?_⟩
  have neg : (-i).val = 19-i.val := by
    rw [ZMod.neg_val,if_neg (by intro h;subst i;norm_num at hi)]
  rw [size,min_eq_right (by omega),←neg,inv_pow]
  exact complement p i

theorem across (p : Clean δ a b) (h : Near δ (ck a b) 1) (j n : F) :
    Near ((arc j*arc n+4)*δ) (b^j.val*a^n.val) (a^n.val*b^j.val) := by
  obtain ⟨u,hu,r⟩ := signed p.oy j
  obtain ⟨v,hv,s⟩ := signed p.ox n
  have t : Near δ (ck u v) 1 := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact Near.swap h
    · exact Near.swap (Near.inv_first h)
    · exact Near.inv_first (Near.swap h)
    · exact Near.inv_first (Near.swap (Near.inv_first h))
  have f := Near.ck_one.mpr (t.pass (size j)).symm
  have k := (f.pass (size n)).symm
  exact ((r.mul s).trans (k.trans (s.mul r).symm)).mono (by unfold size arc;ring_nf;exact le_rfl)

def flatX (j k n : F) := 2*(arc j*arc n+k.val+2*n.val+23)
def flatY (k n : F) := 2*(2*(k.val:ℝ)+2*n.val+1)

theorem flatChart (p : Clean δ a b) (h : Near δ (ck a b) 1)
    (u : Near (2*δ) x a) (v : Near (2*δ) y b) :
    Chart a b x y δ flatX flatY := by
  intro i j k n
  have s (i j k : F) : Near (k.val*δ) (section19 a b i j k) (a^i.val*b^j.val) := by
    have t := (h.pow k.val).left (a^i.val*b^j.val)
    rw [one_pow,mul_one] at t
    exact t
  have m := (across p h j n).left (a^i.val)
  rw [←mul_assoc (a^i.val) (b^j.val),←mul_assoc (a^i.val) (a^n.val)] at m
  constructor
  · have e := ((u.pow n.val).left (section19 a b i j k)).trans ((s i j k).right (a^n.val))
    have q := (p.ox.add_exponents i n).right (b^j.val)
    apply ((((e.trans m).trans q).trans (s (i+n) j (k-n*j)).symm)).mono
    unfold flatX
    linarith only [mul_le_mul_of_nonneg_right (val_bound (k-n*j)) h.pos]
  · have e := ((v.pow n.val).left (section19 a b i j k)).trans ((s i j k).right (b^n.val))
    rw [mul_assoc (a^i.val) (b^j.val)] at e
    have q := (p.oy.add_exponents j n).left (a^i.val)
    apply ((e.trans q).trans (s i (j+n) k).symm).mono
    unfold flatY
    linarith

#print axioms flatChart
end
end MIPStar.Connes.Phase3Obstruction.Flint
