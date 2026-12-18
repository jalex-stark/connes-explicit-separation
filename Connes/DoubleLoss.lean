module

public import Connes.DoubleRules
public import Connes.DoubleRoute

@[expose] public section
/-! DOUBLE §1. Every pair of coarse reports forcing a rejection
has a small joint amplitude. Use this first on the outer questions. -/
namespace MIPStar.Connes.Double
open Square ThomGame.Analysis Finset Crown
open Mux (coarse_sq)
open Nine (twice)
open Mux (Meter)
noncomputable section
variable {d k r l t : ℕ} {T : Rect d k} {c : Test} {w : Roles}

structure Raw (w : Roles) (c : Test) (T : Rect d k) (δ : ℝ) where
  p : J → Meter Reply d
  q : J → Meter Reply k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x j : J) (f : Reply → A) (g : Reply → B) (u : A) (v : B),
    (∀ a b, f a = u → g b = v → check w c x j a b = false) →
    size (((p x).post f).P u*T*((q j).post g).P v) ≤ δ

variable {f : Readout l} {g : Readout t} {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
    {corr : Corr J J (Fin l) (Fin t)}

theorem miss (hc : corr.IsProb) (hs : 1 - (played w c f g).winProb corr ≤ tiny (r*2+4))
    (x j : J) : missProb (played w c f g) corr x j ≤ 2^4 * tiny (r*2+4) := by
  have hp : 0 < (played w c f g).total := by rw [total]; norm_num
  have h := at_le (fun i j => mul_nonneg ((played w c f g).μ_nonneg i j)
    (miss_nonneg (G:=played w c f g) hc i j)) x j
  rw [all_misses hp.ne' hc,Game.μ,show (played w c f g).w x j = 1 from rfl,
    div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at h
  apply h.trans
  rw [mul_comm,total]
  exact mul_le_mul (by norm_num) hs
    (sub_nonneg.mpr ((played w c f g).winProb_le_one hc)) (by positivity)

theorem decode (hc : corr.IsProb) (hs : 1 - (played w c f g).winProb corr ≤ tiny (r*2+4))
    (hr : ∀ x y u v, size ((P x).P u*T*(Q y).P v)^2 = corr x y u v) :
    Nonempty (Raw w c T (tiny r)) := by
  refine ⟨⟨fun x => (P x).post (f x),fun j => (Q j).post (g j),(tiny_pos _).le,?_⟩⟩
  intro A B _ _ _ _ x j F G u v h
  apply to_amplitude (w:=4) (rectHSNorm_nonneg _ _)
  rw [twice,twice,coarse_sq]
  apply le_trans _ (miss hc hs x j)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [hr]
  split
  · rename_i t
    have e : (played w c f g).V x j a b = false := h _ _ t.1 t.2
    rw [e,ite_eq_right (by decide)]
  · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)

namespace Raw
variable {δ : ℝ} (s : Raw w c T δ)

def magic : Magic T (32*δ) where
  p x := (s.p x).obs Prod.fst
  q j := (s.q j).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  test x j a b h := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply s.hit x j Prod.fst Prod.fst a b
    intro u v t w
    simp [check,t,w,h]

#print axioms magic
end Raw
#print axioms decode
end
end MIPStar.Connes.Double
