module

public import Connes.CrownPad
public import Connes.Weighted.Interface

@[expose] public section
/-! A simultaneous identity extension for the two independent-lamp tuples.
Padding preserves exactly the unsigned constraints needed for propagation. -/
namespace MIPStar.Connes.SixReturn

open Crown ThomGame.Analysis ConnesSeven Weighted Move
noncomputable section

variable {d : ℕ} {δ η : ℝ} {B : Six d}

/-- Enlarge by the common scalar summand used in Move.transfer. -/
def padded (B : Six d) : Six (Move.size d) :=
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
      map_inv,map_ck,map_one] using! g.oa.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.ob.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.oc.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.cycle.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.ra.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.rb.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.cd.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.na.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.nb.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.ca.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.cc.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.bc.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.bb.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.tp.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.up.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.qp.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.ta.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.tb.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.tc.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.te.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.move.pad

/-- The coarse centrality constraints survive the same extension. -/
theorem pad_unsigned [NeZero d] (g : B.Unsigned δ η) : (padded B).Unsigned δ η := by
  constructor
  · exact pad_strong g.toStrong
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.za.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.zb.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.zc.pad
  · simpa only [padded,Six.d1,Six.e,Six.u,Six.v,Six.p,Six.q,map_pow,map_ad,
      map_inv,map_ck,map_one] using! g.zr.pad

#print axioms pad_mark
#print axioms pad_unsigned

end
end MIPStar.Connes.SixReturn
