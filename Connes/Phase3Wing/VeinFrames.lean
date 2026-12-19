import Connes.Phase3Wing.VeinPairs
import Connes.Phase3Wing.Shuttle
import Connes.Phase3Wing.VeinStripe
import Connes.Phase3Wing.VeinStripeTwo
import Connes.Phase3Wing.Align

/-! The two costly delayed tests occur only as secondary letters.
Use the initial mirrors of the selectors for the reflection. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Foil Matrix AltPort Square Trit Clip Prism Cross BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k}
  {X : Fin 98 → Obs d}
set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

structure Frames (T : Rect d k) (Q : Clip.Bits 61 k) (δ : ℝ) : Prop where
  direct : ∀ z ∈ starts, Arc T Q z.1 z.2 (3350000*δ)
  turn : Arc T Q 1 30 (3350000*δ)
  left : Arc T Q 0 40 (3350000*δ)
  last : Arc T Q 32 23 (3350000*δ)
  q14 : Arc T Q 2 14 (8600000*δ)
  q16 : Arc T Q 0 16 (8600000*δ)
  q32 : Arc T Q 0 32 (8600000*δ)

theorem frames (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) : Frames T Q δ := by
  have base : Layer scheme find 0 T X Q (12/5*(5/12*δ)) := by
    rw [show 12/5*(5/12*δ) = δ by ring]
    exact layer_zero good (straight n ev)
  obtain ⟨g,h⟩ := lower good base 0 (by decide)
  have a : Raw T Q X scheme (12/5*(5/12*δ)) := by
    rw [show 12/5*(5/12*δ) = δ by ring]
    exact Clip.read_raw ev
  have v : BlockWing.Scope scheme find 0 (wide g) X :=
    ⟨BlockWing.standin_raw good base _,BlockWing.from_rect good a base.nonneg⟩
  have x := Vein.first 0 g h v a 49 76 23 0 0 rfl
  have y := Vein.second 0 g h v a 39 3 93 0 0 rfl
  have z := Vein.second 0 g h v a 60 68 80 0 0 rfl
  have u := Vein.starts_bounds g h
  have same (i : Fin 61) (e : (find i).stage ≤ 0) : standin Q find 0 0 i = Q i := if_pos e
  obtain ⟨b,c,d⟩ := Localized.delayed ev n
  refine ⟨?_,?_,?_,?_,b.mono (by linarith only [n]),c.mono (by linarith only [n]),
    d.mono (by linarith only [n])⟩
  · have sc : starts.all (fun z => decide ((find z.1).stage ≤ 0 ∧ (find z.2).stage ≤ 0)) =
        true := by decide
    intro t k
    have co := of_decide_eq_true (List.all_eq_true.mp sc t k)
    apply Foil.arc (u t k) (same _ co.1) (same _ co.2)
    linarith only [n,mul_le_mul_of_nonneg_right (Truss.upper_le t) n]
  · exact (Foil.arc x (same _ (by decide)) (same _ (by decide)) (by linarith only [n])).switch
  · exact Foil.arc y (same _ (by decide)) (same _ (by decide)) (by linarith only [n])
  · exact (Foil.arc z (same _ (by decide)) (same _ (by decide)) (by linarith only [n])).switch

variable {g : Registers T Q (84000*δ)} {ρ : ℝ}
theorem phases (ev : Actual scheme T X Q δ) (n : 0 ≤ δ) (g : Registers T Q (84000*δ))
    (p q r s : Fin 61) (x y : Bool) (i j : Fin 98)
    (a : (scheme i).key = (p,Trit.bit x)) (b : (q,Trit.bit y) ∈ (scheme i).tests)
    (c : (r,Trit.bit (x ^^ y)) ∈ (scheme i).tests)
    (d : linked (scheme j) s r = true) (f : linked (cut scheme early 1 i) p q = true)
    (e : (find s).stage ≤ 0)
    (u : Arc T Q s p (3350000*δ)) (v : Arc T Q s q (ρ*δ)) (rle : ρ ≤ 8600000)
    (c₁ : (early p).stage ≤ 1) (c₂ : (early q).stage ≤ 1) :
    Foil.Law T Q p q r (23000000*δ) ∧ Foil.Law T Q q p r (23000000*δ) := by
  have base := layer_zero good (straight n ev)
  obtain ⟨P,z,cp⟩ := base.copy s e
  have ls := dual z (Clip.proj Q (s,0)) cp
  have raw := Clip.read_raw ev
  have j₁ := (raw i).tests _ b
  have j₂ := (raw i).tests _ c
  rw [a] at j₁ j₂
  have l := (meet_slot j₁ (Clip.proj Q _)).symm.trans (meet_slot j₂ (Clip.proj Q _))
  have k := (linked_pair (i:=j) (x:=(r,Trit.bit (x ^^ y))) (y:=(s,0)) raw g (by
    simp only [linked,Bool.or_eq_true] at d ⊢
    exact d.symm)).1
  have left : Square.Close (10*δ)
      (T*Clip.read Q (p,Trit.bit x)*Clip.read Q (q,Trit.bit y))
      (T*Clip.read Q (p,Trit.bit x)*Clip.read Q (r,Trit.bit (x ^^ y))) := l.mono (by linarith)
  have right := Foil.across (Clip.proj Q (s,0)) (Clip.proj Q (p,Trit.bit x)) (Clip.proj Q _)
    (Clip.proj Q _) (active_proj (X i)) j₁.key ls (u 0 _) (v 0 _)
    (show Square.Close (108*(32000*δ)) _ _ from k) left
  have e := Balance.rung early_valid Balance.direct ev n
  obtain ⟨_,h⟩ := Layer.obtain_model early_valid e 0 (by decide)
  have t := h.near (p,Trit.bit x) (q,Trit.bit y) i f
  simp only [Clip.read,standin,if_pos c₁,if_pos c₂] at t
  have cap := mul_le_mul_of_nonneg_right rle n
  have m := Foil.pair (η:=23000000*δ) (Clip.proj Q _) left right
    (show Square.Close (108*(644*δ)) _ _ from t)
    (by linarith only [n]) (by linarith only [n,cap]) (by linarith only [n,cap])
  refine ⟨Foil.law x y m.1,Foil.law y x ?_⟩
  rw [Bool.xor_comm y x]
  exact m.2

#print axioms frames
#print axioms phases
end
end MIPStar.Connes.Phase3Wing.Vein
