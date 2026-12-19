import Connes.Phase3Small.Rules

/-! Every pair of coarse reports forcing a rejection
has a small joint amplitude. Use this first on the outer questions. -/
namespace MIPStar.Connes.Phase3Small
open Square AltPort Finset Crown
open Double (Readout Test Reply Lift)
open Frame (played total check)
open Mux (coarse_sq)
open Nine (twice)
open Mux (Meter)
noncomputable section
variable {d k r l t : ℕ} {T : Rect d k} {c : Test} {w : Frame}

structure Raw (w : Frame) (c : Test) (T : Rect d k) (δ : ℝ) where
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
    rw [e,if_neg (by decide)]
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
    simp [check,Duo.edge,t,w,h]

#print axioms magic
end Raw
#print axioms decode
end
end MIPStar.Connes.Phase3Small

/-! The first lift transports any pair of inner events.
The inner tests at this stage apply only along outer edges. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Test Reply Letter Lift)
open Frame (check test)
open Duo (Site edge)
open Mux (Meter)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}

structure Middle (w : Frame) (c : Test) (T : Rect d k) (δ : ℝ) where
  p : Site → Meter Letter d
  q : Site → Meter Letter k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Site), edge u v → ∀ (f : Letter → A) (g : Letter → B) (a : A) (b : B),
    (∀ i j, f i = a → g j = b → test w c u v i j = false) →
    size (((p u).post f).P a*T*((q v).post g).P b) ≤ δ

namespace Raw
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Raw w c T δ) (r : Lift s.magic)

theorem preimage (x j : J) (a b : I)
    (f : Letter → A) (g : Letter → B) (u : A) (v : B)
    (z : ∀ i l, f i = u → g l = v → test w c (x,a) (j,b) i l = false) :
    size (((s.p x).post (f ∘ Prod.snd)).P u *
      ((s.magic.p x).P a * T * (s.magic.q j).P b) *
      ((s.q j).post (g ∘ Prod.snd)).P v) ≤ δ := by
  change size (_ * (((s.p x).post Prod.fst).P a*T*((s.q j).post Prod.fst).P b) * _) ≤ _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (((s.q j).post _).P v),
    Nine.both,Nine.both]
  apply s.hit
  rintro ⟨i,y⟩ ⟨l,z'⟩ k h
  simp only [Prod.mk.injEq,Function.comp_apply] at k h
  obtain ⟨ky,rfl⟩ := k
  obtain ⟨rfl,hz⟩ := h
  simp only [check,z _ _ ky hz,Bool.and_false]

def middle : Middle w c r.state (29446*δ) where
  p u := r.left u ((s.p u.1).post Prod.snd)
  q v := r.right v ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Lift.left,Lift.right,read_pull,read_pull]
    apply le_trans _ (show 920*(32*δ) + 6*δ ≤ 29446*δ by linarith)
    apply r.send u v h _ _ a b s.pos
    rw [twice,twice]
    exact s.preimage u.1 v.1 u.2 v.2 f g a b z

#print axioms middle
end Raw
end
end MIPStar.Connes.Phase3Small
