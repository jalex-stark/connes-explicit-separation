module

/- Adapted from scratch/connes/Relax/Shift.lean, with the new common pad. -/
public import Connes.ATCutPad.Pad
public import Connes.SixReturn.Main

@[expose] public section
/-! Identity extension for both presentations on the new common dimension.
Only unsigned constraints are transported. -/
namespace MIPStar.Connes.ATCutPad

open Crown ThomGame.Analysis ConnesSeven Weighted
noncomputable section

variable {d : ℕ} {δ : ℝ} {u v : UnitaryMatrix d}

theorem pad_range [NeZero d] :
    (99/100:ℝ) ≤ (d:ℝ)/size d ∧ (d:ℝ)/size d ≤ 1 := by
  have p : 0 < (size d:ℝ) := by exact_mod_cast NeZero.pos _
  have h : d ≤ size d := Nat.le_add_right d _
  have t : (extra d : ℝ) * 2^28 ≤ (d:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d (2^28)
  constructor
  · rw [le_div_iff₀ p]
    rw [size,Nat.cast_add]
    linarith only [t,Nat.cast_nonneg (α := ℝ) d]
  · rw [div_le_iff₀ p, one_mul]
    exact_mod_cast h

theorem pad_near [NeZero d] (h : Near δ u v) : Near δ (pad d u) (pad d v) := by
  apply le_trans _ h
  apply (sq_le_sq₀ (unitaryDist_nonneg _ _) (unitaryDist_nonneg _ _)).mp
  rw [pad_dist_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) pad_range.2

theorem unpad [NeZero d] (h : Near (49/100) (pad d u) (pad d v)) : Near (1/2) u v := by
  have m := pow_le_pow_left₀ (unitaryDist_nonneg _ _) h 2
  rw [pad_dist_sq] at m
  apply (sq_le_sq₀ (unitaryDist_nonneg _ _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  linarith only [m,mul_le_mul_of_nonneg_right (pad_range (d := d)).1
    (sq_nonneg (unitaryDist u v))]

theorem unpad_six [NeZero d] (h : Near (7/5) (pad d u) (pad d v)) : Near (141/100) u v := by
  have m := pow_le_pow_left₀ (unitaryDist_nonneg _ _) h 2
  rw [pad_dist_sq] at m
  apply (sq_le_sq₀ (unitaryDist_nonneg _ _) (by norm_num : (0:ℝ) ≤ 141/100)).mp
  linarith only [m,mul_le_mul_of_nonneg_right (pad_range (d := d)).1
    (sq_nonneg (unitaryDist u v))]

namespace Independent

variable {η : ℝ} {B : Six d}

/-- Enlarge by the common scalar summand of ATCutPad.transfer. -/
def padded (B : Six d) : Six (size d) :=
  ⟨pad d B.a, pad d B.b, pad d B.c, pad d B.r, pad d B.t, pad d B.z⟩

theorem pad_H (B : Six d) : (padded B).H = (fun i => pad d (B.H i)) := by
  funext i
  fin_cases i <;> simp [Six.H,Six.d1,Six.e,padded,map_ad]

theorem pad_G (B : Six d) : (padded B).G = (fun i => pad d (B.G i)) := by
  funext i
  fin_cases i <;> simp [Six.G,Six.u,Six.v,Six.d1,Six.e,padded,map_ad]

theorem pad_mark (B : Six d) :
    (padded B).g = pad d B.g ∧ (padded B).l = pad d B.l := by
  simp only [Six.g,Six.l,Six.d1,padded,map_ad,and_self]

/-- All high-precision constraints are preserved by the same homomorphism. -/
theorem pad_strong [NeZero d] (g : B.Strong δ) : (padded B).Strong δ := by
  constructor
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.oa
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ob
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.oc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.cycle
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ra
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.rb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.cd
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.na
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.nb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ca
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.cc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.bc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.bb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.tp
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.up
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.qp
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.ta
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.tb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.tc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.te
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.move

/-- The coarse centrality constraints survive the same extension. -/
theorem pad_unsigned [NeZero d] (g : B.Unsigned δ η) : (padded B).Unsigned δ η := by
  constructor
  · exact pad_strong g.toStrong
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.za
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.zb
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.zc
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using pad_near g.zr

end Independent

namespace Four

open Crown.Base
variable {B : Base d}

/-- Identity extension applied to each of the four literal generators. -/
def padded (B : Base d) : Base (size d) :=
  ⟨pad d B.a,pad d B.r,pad d B.t,pad d B.y⟩

theorem inputs [NeZero d] (g : B.Inputs δ) : (padded B).Inputs δ := by
  constructor
  · simpa only [padded,map_pow,map_one]
      using pad_near g.order
  · simpa only [padded,map_pow,map_one]
      using pad_near g.cycle
  · simpa only [padded,map_ck,map_one]
      using pad_near g.ra
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.rb
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.cd
  · simpa only [padded,map_ck,map_one,z,map_pow]
      using pad_near g.za
  · simpa only [padded,map_ck,map_one,z,map_pow]
      using pad_near g.zr
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.na
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.nb
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.tp
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.up
  · simpa only [padded,map_ck,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.qp
  · simpa only [padded,map_ck,map_one]
      using pad_near g.ta
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.tb
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.tc
  · simpa only [padded,map_ck,map_one,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.te
  · simpa only [padded,map_ck,b,c,d1,e,Base.u,Base.v,p,q,map_ad,map_inv]
      using pad_near g.move

theorem pad_H (B : Base d) :
    (padded B).H = (fun i => pad d (B.H i)) := by
  funext i
  fin_cases i <;> simp [H,b,c,d1,e,padded,map_ad]

theorem pad_G (B : Base d) :
    (padded B).G = (fun i => pad d (B.G i)) := by
  funext i
  fin_cases i <;> simp [G,Base.u,Base.v,b,c,d1,e,padded,map_ad]

theorem pad_mark (B : Base d) :
    (padded B).g = pad d B.g ∧ (padded B).l = pad d B.l := by
  simp only [g,l,d1,c,b,z,padded,map_ad,map_pow,and_self]

end Four

end
end MIPStar.Connes.ATCutPad
