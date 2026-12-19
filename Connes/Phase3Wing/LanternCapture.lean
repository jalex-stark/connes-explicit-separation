import Connes.Phase3Small.BeamDeliver

/-! Split the actual missed mass according to the first sign. Only
sign-agreeing events are charged for a failed payload rectangle. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix Finset AltPort Crown Phase3Small
open Double (Test bitA bitB Readout Reply Letter)
open Duo (Site edge)
open Mux (Meter coarse_sq)
open Nine (twice read_pull)
open Phase3Small.Mask (played)
noncomputable section
variable {d k l t : ℕ} {T : Rect d k} {w : Mask} {c : Test} {δ : ℝ}
  {f : Readout l} {g : Readout t} {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
  {corr : Corr J J (Fin l) (Fin t)}

def parity (f : Readout l) (g : Readout t) : Game J J (Fin l) (Fin t) where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V x y a b := decide (edge (x,(f x a).1) (y,(g y b).1))

def payload (w : Mask) (c : Test) (f : Readout l) (g : Readout t) : Game J J (Fin l) (Fin t) where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V x y a b := !(parity f g).V x y a b || (played w c f g).V x y a b

theorem partition (i j : J) :
    missProb (parity f g) corr i j + missProb (payload w c f g) corr i j =
      missProb (played w c f g) corr i j := by
  rw [missProb,missProb,missProb,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [payload,parity,played,Mask.check]
  by_cases h : edge (i,(f i a).1) (j,(g j b).1) <;> simp [h]

def Strong (w : Mask) (c : Test) (T : Rect d k) (β : ℝ)
    (p : J → Meter Reply d) (q : J → Meter Reply k) : Prop :=
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x j : J) (F : Reply → A) (G : Reply → B) (u : A) (v : B),
    (∀ a b, F a = u → G b = v → edge (x,a.1) (j,b.1) ∧ w.check c x j a b = false) →
    size (((p x).post F).P u*T*((q j).post G).P v) ≤ β

structure Split (w : Mask) (c : Test) (T : Rect d k) (δ : ℝ) where
  s : Packet w.p c T δ
  α : ℝ
  β : ℝ
  ha : 0 ≤ α
  hb : 0 ≤ β
  sp : α^2 + β^2 ≤ δ^2
  strong : Strong w c T β s.p s.q
  cost : energy s.rates ≤ 4*α^2

theorem capture (hd : 0 ≤ δ) (hc : corr.IsProb) (hs : 9*(1 - (played w c f g).winProb corr) ≤ δ^2)
    (hr : ∀ x y u v, size ((P x).P u*T*(Q y).P v)^2 = corr x y u v) :
    Nonempty (Split w c T δ) := by
  let a₀ := ∑ i, ∑ j, missProb (parity f g) corr i j
  let b₀ := ∑ i, ∑ j, missProb (payload w c f g) corr i j
  have ha : 0 ≤ a₀ := sum_nonneg fun i _ => sum_nonneg fun j _ => miss_nonneg hc i j
  have hb : 0 ≤ b₀ := sum_nonneg fun i _ => sum_nonneg fun j _ => miss_nonneg hc i j
  have sp : a₀ + b₀ ≤ δ^2 := by
    simp only [a₀,b₀,← sum_add_distrib,partition]
    exact Mask.Entry.whole hc hs
  have sr : Strong w c T (Real.sqrt b₀) (fun x => (P x).post (f x)) (fun j => (Q j).post (g j)) := by
    intro A B _ _ _ _ x j F G u v h
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hb,twice,twice,coarse_sq]
    apply le_trans _ (at_le (fun i j => miss_nonneg (G:=payload w c f g) hc i j) x j)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [hr]
    split
    · rename_i t
      obtain ⟨e,z⟩ := h (f x a) (g j b) t.1 t.2
      have eq : (payload w c f g).V x j a b = false := by
        simp only [payload,parity,played,decide_eq_true e,z,Bool.not_true,Bool.false_or]
      rw [eq,if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  refine ⟨⟨⟨⟨fun x => (P x).post (f x),fun j => (Q j).post (g j),hd,?_⟩,?_⟩,
    Real.sqrt a₀,Real.sqrt b₀,Real.sqrt_nonneg _,Real.sqrt_nonneg _,?_,sr,?_⟩⟩
  · intro A B _ _ _ _ x j F G u v h
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hd).mp
    rw [twice,twice,coarse_sq]
    apply le_trans _ (Mask.Entry.limit hc hs x j)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [hr]
    split
    · rename_i t
      have e : (played w c f g).V x j a b = false := w.weaker c (h _ _ t.1 t.2)
      rw [e,if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  · intro i j b
    simp only [twice]
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hd).mp
    apply le_trans _ (Mask.Entry.limit hc hs i j)
    refine Phase3Gap.parity_le _ _ _ _ _ b (hr i j) ?_
    intro a b hv
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1
  · rwa [Real.sq_sqrt ha,Real.sq_sqrt hb]
  rw [energy,sum_comm,Real.sq_sqrt ha]
  simp only [a₀,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simp only [Packet.rates,twice,mul_pow]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Phase3Gap.parity_le _ _ _ _ _ true (hr i j) ?_
  intro a b hv
  exact of_decide_eq_true hv

theorem Split.preimage (data : Split w c T δ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x j : J) (a b : I) (e : edge (x,a) (j,b))
    (f : Letter → A) (g : Letter → B) (u : A) (v : B)
    (z : ∀ i l, f i = u → g l = v → w.test c (x,a) (j,b) i l = false) :
    size (((data.s.p x).post (f ∘ Prod.snd)).P u *
      ((data.s.magic.p x).P a * T * (data.s.magic.q j).P b) *
      ((data.s.q j).post (g ∘ Prod.snd)).P v) ≤ data.β := by
  change size (_ * (((data.s.p x).post Prod.fst).P a*T*((data.s.q j).post Prod.fst).P b) * _) ≤ _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (((data.s.q j).post _).P v),
    Nine.both,Nine.both]
  apply data.strong
  rintro ⟨i,y⟩ ⟨l,z'⟩ k h
  simp only [Prod.mk.injEq,Function.comp_apply] at k h
  obtain ⟨ky,rfl⟩ := k
  obtain ⟨rfl,hz⟩ := h
  exact ⟨e,by simp only [Mask.check,z _ _ ky hz,Bool.and_false]⟩

#print axioms Split.preimage
#print axioms partition
#print axioms capture
end
end MIPStar.Connes.Phase3Wing.Lantern
