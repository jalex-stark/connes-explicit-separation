import Connes.Phase3Wing.TwillLayer
import Connes.Phase3Gap.Payload
import Connes.Phase3Gap.PointForce

/-! Use the preserved tag bits for copied payload questions.
Four such comparisons and one rejected rectangle cost 512 in all. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Finset Mux Crown Phase3Gap
open Tradeoff.Single
open Double (bitA join)
noncomputable section
variable {a b n m d k : ℕ} {p : Plan a b n m} {c : Weft.Play n m}
  {T : Rect d k} {δ θ : ℝ} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid c}
  (t : Echo ((grid p c v).pass r) (p.board c) P Q T θ)

namespace Echo
include t in
theorem read_bit {u : SlotA a} {w : SlotB b} {i : Fin n} {j : Fin m}
    (hm : r u.1 w.1) (h : p.compat u w) (hu : p.left u = some i) (hw : p.right w = some j)
    (f g : I → Bool) (hf : ∀ a b, c.check i j a b = true → f a = g b) (b : Bool) :
    Square.Close θ (((P u).post f).P b * T) (T * ((Q w).post g).P b) := by
  apply t.send u w ⟨hm,h⟩ f g _ b
  intro a l z
  simp only [Plan.board,hu,hw] at z
  exact hf _ _ z

include t in
theorem correct (i : Fin n) (j : Fin m) (hj : j ∈ c.choices i) (u : I)
    (extra : covers p r i j) :
    Square.Close (4*θ) (((P (p.x i)).post id).P u * T)
      (((P (p.pass i j)).post id).P u * T) := by
  by_cases eq : p.pass i j = p.x i
  · rw [eq]
    exact (Square.Close.refl _).mono (by linarith only [t.pos])
  obtain ⟨hu,_,h⟩ := v.all i j hj
  obtain ⟨c0m,c0u,c1m,c1u,f0,f1⟩ := h.resolve_left eq
  obtain ⟨e0m,e0u,e1m,e1u⟩ := extra.2.resolve_left eq
  have m0 := read_bit t e0m c0m (v.first i) (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 (bitA 0 u)
  have m1 := read_bit t e1m c1m (v.first i) (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 (bitA 1 u)
  have u0 := read_bit t e0u c0u hu (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 (bitA 0 u)
  have u1 := read_bit t e1u c1u hu (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 (bitA 1 u)
  have jm  := Double.join (Meter.proj _ _) (Meter.proj _ _) m0 m1
  have ju  := Double.join (Meter.proj _ _) (Meter.proj _ _) u0 u1
  rw [Delivered.pair_id] at jm ju
  exact (jm.trans ju.symm).mono (by linarith)

def payload (s : Errors ((grid p c v).pass r) (p.board c) P Q T δ)
    (extra : ∀ i j, j ∈ c.choices i → covers p r i j) :
    Weft.Trial c T (32*(δ+4*θ)) where
  P i := (P (p.x i)).obs id
  Q j := (Q (p.y j)).obs id
  pos := by linarith only [s.pos,t.pos]
  test i j hj u w bad := by
    obtain ⟨hu,hc,_⟩ := v.all i j hj
    have h := s.hit _ _ ⟨(extra i j hj).1,hc⟩ id id u w (by
      intro x y h1 h2
      change x = u at h1
      change y = w at h2
      simp [Plan.board,hu,v.last,h1,h2,bad])
    have f := ((correct t i j hj u (extra i j hj)).rproj (((Q (p.y j)).post id).proj w)).bound
    apply (mul_le_mul_of_nonneg_left f (by norm_num : (0 : ℝ) ≤ 32)).trans
    linarith only [h]

#print axioms payload
end Echo
end
end MIPStar.Connes.Phase3Wing.Twill
