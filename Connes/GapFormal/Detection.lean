import Connes.GapFormal.Reservations

/-! Dinur/paper/costreuse.tex sec:reuse and costdirect.tex eq:twosquare.
An explicit accounting of events at a fixed common vector. The space
may include local dilations of decoded submeasurements. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Finset Matrix
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real

/-- Data and inequalities before the three centers are moved. The two failures and the
two-success comparison all live on the same address law (sec:reuse). -/
structure Detection (t : Tariff) (e : Ledger) (N δ : ℝ) where
  T : Type
  ι : Type
  [ft : Fintype T]
  [fi : Fintype ι]
  p : Draw T
  ξ : ι → ℂ
  a : Focus T ι t.c
  d : Focus T ι t.c
  f : Focus T ι 0
  R : ℝ
  E : ℝ
  mass : N₂ ξ = N
  mean : W.mixedShare*a.correction p ξ+W.mixedShare*d.correction p ξ+
    W.ν .full*f.correction p ξ = 0
  var : W.mixedShare*a.variation p ξ+W.mixedShare*d.variation p ξ+
    W.ν .full*f.variation p ξ = δ
  detect : W.γ*N₂ ξ ≤ a.common p ξ + d.common p ξ + f.common p ξ
  failures : a.localMass p+d.localMass p ≤ 2*t.T*e.mixed
  transcript : e.Transcript t R E
  success : f.localMass p ≤ (2*R+√(t.TB*e.B))^2



/-- Combine the actual events before using the independent-law variance (sec:reuse). -/
theorem Detection.bound {t : Tariff} {e : Ledger} {N δ q η : ℝ} {r : Reserve}
    (d : Detection t e N δ) (h : r.Valid t q η) :
    W.γ*(N+δ) ≤ η*e.measured q+(r.b+W.γ)*δ := by
  letI := d.ft
  letI := d.fi
  have he := d.a.three d.p d.ξ d.d d.f h.center W.shares.2.1.le h.mixed h.full
    W.shares.1 d.mean d.var d.detect
  rw [d.mass] at he
  exact he.trans (add_le_add_left ((add_le_add
    (div_le_div_of_nonneg_right d.failures h.mixed.price.le)
    (div_le_div_of_nonneg_right d.success h.full.price.le)).trans
    (h.measured e d.transcript)) _)

#print axioms Detection.bound
end MIPStar.GapFormal.ScalePrice
