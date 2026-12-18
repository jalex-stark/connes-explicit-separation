module

public import Connes.Cross.Registers
public import Connes.ClipRecipe

@[expose] public section
/-! One observed branch and its image by a selector yield the whole
parity. Conversely an approximate parity fills a missing trit. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ η : ℝ} {p q r s : U d}
  {V : U k} {Q : Clip.Bits w k} {P : Obs d} {a b c : Pin w}

theorem dual_add (g : Step η T T s V)
    (h : Slide T δ s q true) (t : Slide T δ s (q*p) false) :
    Square.Close (δ+η+(δ+η)) (L s (L q (T+L p T)))
      (R V (-(L q (T-L p T)))) := by
  have j := (show Square.Close δ (L (s*(q*p)) T) (L (q*p*s) T) from t).trans
    (show Square.Close η (L (q*p*s) T) (R V (L (q*p) T)) by
      rw [L_mul (q*p) s,← LR]; exact Square.Close.L g (q*p))
  have u := (show Square.Close δ (L (s*q) T) (L (-(q*s)) T) from h).trans
    (show Square.Close η (L (-(q*s)) T) (-(R V (L q T))) by
      rw [L_neg,L_mul,← LR]; exact (Square.Close.L g q).neg)
  rw [add_L,add_L,sub_L,R,Matrix.neg_mul,Matrix.sub_mul,neg_sub,
    ← L_mul q p,← L_mul,← L_mul,sub_eq_add_neg,add_comm (_*V.val)]
  exact u.add j

theorem dual_sub (g : Step η T T s V)
    (h : Slide T δ s r false) (t : Slide T δ s (r*p) true) :
    Square.Close (δ+η+(δ+η)) (L s (L r (T+L p T))) (R V (L r (T-L p T))) := by
  have j := (show Square.Close δ (L (s*(r*p)) T) (L (-(r*p*s)) T) from t).trans
    (show Square.Close η (L (-(r*p*s)) T) (-(R V (L (r*p) T))) by
      rw [L_neg,L_mul (r*p) s,← LR]; exact (Square.Close.L g (r*p)).neg)
  have u := (show Square.Close δ (L (s*r) T) (L (r*s) T) from h).trans
    (show Square.Close η (L (r*s) T) (R V (L r T)) by
      rw [L_mul,← LR]; exact Square.Close.L g r)
  rw [add_L,add_L,sub_L,R,Matrix.sub_mul,← L_mul r p,← L_mul,← L_mul,sub_eq_add_neg]
  exact u.add j

theorem complete_raw {W : U k} (m : Step (80*δ) T T s V) (x : Step (80*δ) T T p W)
    (h : Square.Close (2048*δ) (L q (T+L p T)) (L r (T+L p T)))
    (hp : Slide T η s p true) (hq : Slide T η s q true) (hr : Slide T η s r false)
    (n : 0 ≤ η) (e : 0 ≤ δ) : AtVec T (8*η+4096*δ) (q*p) r := by
  have l := Slide.append hq hp x
  have v := Slide.append hr hp x
  rw [show (true ^^ true) = false by decide] at l
  rw [show (false ^^ true) = true by decide] at v
  have b : η ≤ η+2*(80*δ)+η := by linarith only [e,n]
  have y := dual_add m (hq.mono b) l
  have z := dual_sub m (hr.mono b) v
  have t := (((y.symm.trans (h.L s)).trans z).R V⁻¹).neg
  rw [← R_mul,← R_mul,mul_inv_cancel,R_one,R_one,neg_neg] at t
  rw [add_L,add_L] at h
  rw [sub_L,sub_L] at t
  have w := reverse h t
  rw [show ∀ X Y : Rect d k, (X+Y)-(X-Y) = Y+Y by intros; abel,
      show ∀ X Y : Rect d k, (X+Y)-(-(X-Y)) = X+X by intros; abel] at w
  rw [AtVec,L_mul]
  exact doubled w (by linarith only [e,n])

namespace Registers

variable (g : Registers T Q δ)

theorem complete {i : Pin w} (h : g.Branch a b c)
    (hp : Slide T η (g.u i) (g.u a) true)
    (hq : Slide T η (g.u i) (g.u b) true)
    (hr : Slide T η (g.u i) (g.u c) false) (n : 0 ≤ η) :
    AtVec T (8*η+4096*δ) (g.u b * g.u a) (g.u c) :=
  complete_raw (g.mirrored i) (g.mirrored a) h hp hq hr n g.nonneg

/-- The parity also identifies the conditioned yes-yes intersections. -/
theorem slot (t : AtVec T η (g.u a * g.u b) (g.u c)) :
    Square.Close (2*η+160*δ) (T*read Q a*read Q b) (T*read Q a*read Q c) := by
  have v := t.left (g.u a)
  rw [← mul_assoc,involution,one_mul] at v
  rw [AtVec,L_mul] at t v
  have j := t.add v
  simp only [u,sign_L,Matrix.mul_sub,Matrix.mul_add] at j
  have w : Square.Close (η+η)
      ((g.left a*(g.left b*T)+g.left a*(g.left b*T))+
       (g.left a*(g.left b*T)+g.left a*(g.left b*T)))
      ((g.left a*(g.left c*T)+g.left a*(g.left c*T))+
       (g.left a*(g.left c*T)+g.left a*(g.left c*T))) := by
    rw [Square.Close] at j ⊢
    convert j using 2
    abel
  have k := (rectHSNorm_nonneg _ _).trans t
  have z := doubled (doubled w (b := η) (by linarith)) (b := 2*η) (by linarith)
  exact ((active_product (g.left_proj a) (Clip.proj Q b) (g.agree b)
    (g.agree a)).symm.trans z).trans
    (active_product (g.left_proj a) (Clip.proj Q c) (g.agree c) (g.agree a)) |>.mono
      (by linarith)

end Registers

theorem other_slot {A B C : M k} (n : 0 ≤ δ) (v : IsStarProjection B)
    (u : IsStarProjection C) (h : Meet T P A B δ)
    (t : Square.Close η (T*A*B) (T*A*C)) :
    Meet T P A C (η+8*δ) := by
  have q := (rectHSNorm_nonneg _ _).trans t
  have g := (meet_slot h v).trans t
  refine ⟨h.key.mono (by linarith),?_,?_⟩
  · have z := g.rproj u.one_sub
    rw [Matrix.mul_assoc _ C (1-C),show C*(1-C) = 0 by
      rw [mul_sub,mul_one,u.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at z
    exact (Wire.of_zero z).trans (by linarith)
  · have w := (g.rproj u)
    rw [Matrix.mul_assoc _ C C,u.isIdempotentElem.eq] at w
    have m := (h.key.rproj u).trans w.symm
    rw [active,Matrix.add_mul,Matrix.add_mul,Square.Close] at m
    change size (P.P 0*T*C + P.P 1*T*C - P.P 0*T*C) ≤ _ at m
    rw [show ∀ A B : Rect d k, A+B-A = B by intros; abel] at m
    exact le_trans m (by linarith)

private theorem raise_slot {A B : M k} (h : Meet T P A B δ) (t : δ ≤ η) :
    Meet T P A B η := ⟨h.key.mono (by linarith),h.on.trans t,h.off.trans t⟩

theorem recover_triple (g : Registers T Q δ) (t : AtVec T η (g.u a * g.u b) (g.u c))
    (h : Near T (read Q a) (read Q b) δ) :
    ∃ Z, Plays T Q Z ⟨a,[b,c]⟩ (2*η+5280*δ) := by
  have n := g.nonneg
  have q := (rectHSNorm_nonneg _ _).trans t
  have copy (x : Pin w) : Copy T (read Q x) δ :=
    ⟨_,g.left_proj x,g.agree x⟩
  obtain ⟨z,v⟩ := build n (Clip.proj Q _) (Clip.proj Q _) (copy a) (copy b) h
  refine ⟨z,v.key.mono (by linarith),?_⟩
  intro x hx
  change x ∈ [b,c] at hx
  rw [List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact raise_slot v (by linarith)
  · exact raise_slot (other_slot (by positivity) (Clip.proj Q _) (Clip.proj Q _) v
      (g.slot t)) (by linarith)

end
end MIPStar.Connes.Cross
