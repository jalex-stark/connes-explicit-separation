import Connes.Phase3Obstruction.SolarInvoice

/-! Tighten only the six relations governing the central coordinate
of a noncommuting lamp pair. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted ConnesSeven Heat ATCutPad ATCutPad.Independent
variable {d : ℕ} {B : Six d} {δ : ℝ}
set_option maxHeartbeats 900000

structure Refined (B : Six d) (δ : ℝ) : Prop where
  regular : Ray.Regular B δ
  na : Near (3/8*δ) (ck (ck B.a B.b) B.a) 1
  nb : Near (3/8*δ) (ck (ck B.a B.b) B.b) 1
  ca : Near (3/8*δ) (ck (ck B.c B.a) B.a) 1
  cc : Near (3/8*δ) (ck (ck B.c B.a) B.c) 1
  bc : Near (3/8*δ) (ck (ck B.b B.c) B.c) 1
  bb : Near (3/8*δ) (ck (ck B.b B.c) B.b) 1

theorem Refined.pad [NeZero d] (g : Refined B δ) : Refined (padded B) δ := by
  constructor
  · exact g.regular.pad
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

#print axioms Refined.pad
end MIPStar.Connes.Phase3Obstruction.Sundial
