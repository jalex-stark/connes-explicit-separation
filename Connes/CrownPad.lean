module

public import Connes.CrownFinish
public import Connes.Move.Pad
public import Connes.Spin

@[expose] public section
/-! FINITE2 §7, alternative to rank trimming. The spare dimension is
fixed before reconstructing either algebra. It is shared by both. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis ConnesSeven Move
noncomputable section
variable {d : ℕ} {δ : ℝ} {B : Base d} {u v : UnitaryMatrix d}

/-- Both actions are extended by the identity on precisely floor(d/2^120)
extra coordinates. -/
def Base.padded (B : Base d) : Base (Move.size d) :=
  ⟨pad d B.a,pad d B.r,pad d B.t,pad d B.y⟩

theorem pad_range [NeZero d] :
    (1/2:ℝ) ≤ (d:ℝ)/Move.size d ∧ (d:ℝ)/Move.size d ≤ 1 := by
  have p : 0 < (Move.size d:ℝ) := by exact_mod_cast NeZero.pos _
  have h : d ≤ Move.size d := Nat.le_add_right d _
  have t : Move.size d ≤ d+d := Nat.add_le_add_left (Nat.div_le_self d _) d
  constructor
  · rw [le_div_iff₀ p]
    have w : (Move.size d:ℝ) ≤ (d:ℝ) + d := by exact_mod_cast t
    linarith only [w]
  · rw [div_le_iff₀ p, one_mul]
    exact_mod_cast h

theorem Near.pad [NeZero d] (h : Near δ u v) : Near δ (Move.pad d u) (Move.pad d v) := by
  apply le_trans _ h
  apply (sq_le_sq₀ (unitaryDist_nonneg _ _) (unitaryDist_nonneg _ _)).mp
  rw [pad_dist_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) pad_range.2

theorem unpad [NeZero d] (h : Near (1/4) (pad d u) (pad d v)) : Near (1/2) u v := by
  have m := pow_le_pow_left₀ (unitaryDist_nonneg _ _) h 2
  rw [pad_dist_sq] at m
  apply (sq_le_sq₀ (unitaryDist_nonneg _ _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  linarith only [m,mul_le_mul_of_nonneg_right (pad_range (d := d)).1
    (sq_nonneg (unitaryDist u v))]

theorem Base.Inputs.padded [NeZero d] (g : B.Inputs δ) : B.padded.Inputs δ := by
  constructor
  · simpa only [padded,map_pow,map_one]
      using! g.order.pad
  · simpa only [padded,map_pow,map_one]
      using! g.cycle.pad
  · simpa only [padded,map_ck,map_one]
      using! g.ra.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.rb.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.cd.pad
  · simpa only [padded,map_ck,map_one,z,map_pow]
      using! g.za.pad
  · simpa only [padded,map_ck,map_one,z,map_pow]
      using! g.zr.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.na.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.nb.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.tp.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.up.pad
  · simpa only [padded,map_ck,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.qp.pad
  · simpa only [padded,map_ck,map_one]
      using! g.ta.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.tb.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.tc.pad
  · simpa only [padded,map_ck,map_one,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.te.pad
  · simpa only [padded,map_ck,b,c,d1,e,u,v,p,q,map_ad,map_inv]
      using! g.move.pad

theorem Base.pad_h (B : Base d) :
    B.padded.H = (fun i => pad d (B.H i)) := by
  funext i
  fin_cases i <;> simp [H,b,c,d1,e,padded,map_ad]

theorem Base.pad_g (B : Base d) :
    B.padded.G = (fun i => pad d (B.G i)) := by
  funext i
  fin_cases i <;> simp [G,Base.u,Base.v,b,c,d1,e,padded,map_ad]

theorem Base.pad_mark (B : Base d) :
    B.padded.g = pad d B.g ∧ B.padded.l = pad d B.l := by
  simp only [g,l,d1,c,b,z,padded,map_ad,map_pow,and_self]

#print axioms Base.Inputs.padded
#print axioms unpad

end
end MIPStar.Connes.Crown
