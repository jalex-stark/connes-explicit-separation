import Connes.GapFormal.FocusBalance

/-! Dinur/paper/costreuse.tex, exact centering in the game-level
detection structure, allowing one common local dilation on each side. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X T I : Type} [Fintype X] [Fintype T] [Fintype I]

open Real
namespace Origins

omit [Fintype I] in
/-- A point draw has its observed vector as its mean (sec:reuse). -/
lemma point_mean (x : X) (u : X → I → ℂ) : (Draw.point x).mean u = u x := by
  classical
  simp [Draw.mean,Draw.point,ite_smul]

omit [Fintype I] [Fintype T] in
/-- The full-prompt center is the arithmetic midpoint of the observed vectors (sec:reuse). -/
lemma full_mid (b : T → X × X) (u v : X → I → ℂ) (z : T) :
    (fullPair b).center u v z = (1/2:ℝ) • (u (b z).1+v (b z).2) := by
  rw [center,Draw.center,fullPair,point_mean,point_mean]

omit [Fintype T] in
/-- Choosing the midpoint incurs zero displacement (sec:reuse). -/
lemma fixed_move (a : Origins T X) (u v : X → I → ℂ) (z : T) :
    N₂ (a.center u v z-a.center u v z) ≤ 0*a.variance u v z := by
  simp [BridgeJoin.sq]

variable {p : Draw T} {m : Menu X} {l r : T → LocalTests X} {b : T → X × X}
  {t : Tariff} (e : Ledger) (u v : X → I → ℂ)
  (E D H : T → Op I) (C K : T → I → ℂ)
  (he : ∀ z, Orth (E z)) (hd : ∀ z, Orth (D z)) (hh : ∀ z, Orth (H z))
  (hc : ∀ z, N₂ ((localPair l).center u v z-C z) ≤ t.c*(localPair l).variance u v z)
  (hk : ∀ z, N₂ ((localPair r).center u v z-K z) ≤ t.c*(localPair r).variance u v z)

include he hd hh hc hk in
/-- Deducing Detection from three concrete event estimates. The variance and centering equalities
are derived from marginal identities (sec:reuse). -/
theorem Margins.detection (h : Margins p m l r b) {R Y : ℝ}
    (ht : e.Transcript t R Y)
    (h₀ : let ξ := m.ν.center m.ν u v
          W.γ*N₂ ξ ≤ p.E (fun z => N₂ (E z *ᵥ ξ))+p.E (fun z => N₂ (D z *ᵥ ξ))+
            p.E (fun z => N₂ (H z *ᵥ ξ)))
    (h₁ : p.E (fun z => N₂ (E z *ᵥ C z))+p.E (fun z => N₂ (D z *ᵥ K z)) ≤
      2*t.T*e.mixed)
    (h₂ : p.E (fun z => N₂ (H z *ᵥ ((1/2:ℝ) • (u (b z).1+v (b z).2)))) ≤
      (2*R+√(t.TB*e.B))^2) :
    Nonempty (Detection t e (N₂ (m.ν.center m.ν u v))
      (m.ν.variation m.ν u v (m.ν.center m.ν u v))) := by
  have hf := fixed_move (fullPair b) u v
  refine ⟨⟨T,I,p,m.ν.center m.ν u v,(localPair l).focus u v E C he hc,
    (localPair r).focus u v D K hd hk,
    (fullPair b).focus u v H ((fullPair b).center u v) hh hf,R,Y,
    rfl,?_,?_,h₀,h₁,ht,?_⟩⟩
  · rw [offset,offset,offset,h.balance]
    exact zero_mean _ _ _
  · rw [deviation,deviation,deviation,h.balance]
    rfl
  · simpa only [Focus.localMass,focus,full_mid] using h₂

end Origins
#print axioms Origins.full_mid
#print axioms Origins.Margins.detection
end MIPStar.GapFormal.ScalePrice
