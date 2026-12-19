import Connes.Phase3Small.Branch

namespace MIPStar.Connes.Phase3Small.Mask
open Square Matrix Finset AltPort Crown
open Double (Test bitA bitB Readout Reply Letter)
open Duo (Site edge)
open Mux (Meter coarse_sq)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {w : Mask} {c : Test} {δ : ℝ}

def Strong (w : Mask) (c : Test) (T : Rect d k) (δ : ℝ)
    (p : J → Meter Reply d) (q : J → Meter Reply k) : Prop :=
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x j : J) (f : Reply → A) (g : Reply → B) (u : A) (v : B),
    (∀ a b, f a = u → g b = v → check w c x j a b = false) →
    size (((p x).post f).P u*T*((q j).post g).P v) ≤ δ

def Deep (w : Mask) (s : Aligned w.p c T δ) : Prop :=
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Site), edge u v → ∀ (f : Letter → A) (g : Letter → B) (a : A) (b : B),
    (∀ i j, f i = a → g j = b → w.test c u v i j = false) →
    size (((s.p u).post f).P a*T*((s.q v).post g).P b) ≤ δ

namespace Entry
variable {l t : ℕ} {f : Readout l} {g : Readout t}
  {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
  {corr : Corr J J (Fin l) (Fin t)}

theorem whole (hc : corr.IsProb) (hs : 9*(1 - (played w c f g).winProb corr) ≤ δ^2) :
    (∑ i, ∑ j, missProb (played w c f g) corr i j) ≤ δ^2 := by
  have hp : (played w c f g).total ≠ 0 := by rw [Mask.total]; norm_num
  have v := all_misses hp hc
  have he : ∀ i j, (played w c f g).w i j = 1 := fun _ _ => rfl
  simp only [Game.μ,Mask.total,he,← Finset.mul_sum] at v
  linarith only [v,hs]

theorem limit (hc : corr.IsProb) (hs : 9*(1 - (played w c f g).winProb corr) ≤ δ^2)
    (x j : J) : missProb (played w c f g) corr x j ≤ δ^2 :=
  (at_le (fun i j => miss_nonneg (G:=played w c f g) hc i j) x j).trans (whole hc hs)

theorem capture (hd : 0 ≤ δ) (hc : corr.IsProb) (hs : 9*(1 - (played w c f g).winProb corr) ≤ δ^2)
    (hr : ∀ x y u v, size ((P x).P u*T*(Q y).P v)^2 = corr x y u v) :
    ∃ s : Packet w.p c T δ, Strong w c T δ s.p s.q ∧ energy s.rates ≤ 4*δ^2 := by
  have sr : Strong w c T δ (fun x => (P x).post (f x)) (fun j => (Q j).post (g j)) := by
    intro A B _ _ _ _ x j F G u v h
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hd).mp
    rw [twice,twice,coarse_sq]
    apply le_trans _ (limit hc hs x j)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [hr]
    split
    · rename_i t
      have e : (played w c f g).V x j a b = false := h _ _ t.1 t.2
      rw [e,if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  refine ⟨⟨⟨fun x => (P x).post (f x),fun j => (Q j).post (g j),hd,?_⟩,?_⟩,sr,?_⟩
  · intro A B _ _ _ _ x j F G u v h
    exact sr x j F G u v fun a b ha hb => w.weaker c (h a b ha hb)
  · intro i j b
    simp only [twice]
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hd).mp
    apply le_trans _ (limit hc hs i j)
    refine Phase3Gap.parity_le _ _ _ _ _ b (hr i j) ?_
    intro a b hv
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1

  rw [energy,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (whole hc hs) (show (0:ℝ) ≤ 4 by norm_num))
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simp only [Packet.rates,twice,mul_pow]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Phase3Gap.parity_le _ _ _ _ _ true (hr i j) ?_
  intro a b hv
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1

#print axioms whole
#print axioms capture
end Entry

variable {s : Packet w.p c T δ} (t : Strong w c T δ s.p s.q)
include t

theorem preimage {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x j : J) (a b : I)
    (f : Letter → A) (g : Letter → B) (u : A) (v : B)
    (z : ∀ i l, f i = u → g l = v → test w c (x,a) (j,b) i l = false) :
    size (((s.p x).post (f ∘ Prod.snd)).P u *
      ((s.magic.p x).P a * T * (s.magic.q j).P b) *
      ((s.q j).post (g ∘ Prod.snd)).P v) ≤ δ := by
  change size (_ * (((s.p x).post Prod.fst).P a*T*((s.q j).post Prod.fst).P b) * _) ≤ _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (((s.q j).post _).P v),
    Nine.both,Nine.both]
  apply t
  rintro ⟨i,y⟩ ⟨l,z'⟩ k h
  simp only [Prod.mk.injEq,Function.comp_apply] at k h
  obtain ⟨ky,rfl⟩ := k
  obtain ⟨rfl,hz⟩ := h
  simp only [check,z _ _ ky hz,Bool.and_false]

theorem deep (h : energy s.rates ≤ 4*δ^2) (r : Transfer (s.gauge h)) :
    Deep w (s.first h r) := by
  intro A B _ _ _ _ u v e f g a b z
  simp only [Packet.first,Transfer.left,Transfer.right,read_pull,read_pull]
  apply le_trans _ (show drift (7/2*δ) δ (21/4*δ)+3*δ ≤ 127*δ by
    linarith only [Packet.first_drift s.pos,s.pos])
  apply r.send u v e _ _ a b s.pos
  rw [twice,twice]
  exact preimage t u.1 v.1 u.2 v.2 f g a b z

#print axioms deep
end
end MIPStar.Connes.Phase3Small.Mask
