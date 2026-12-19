import Connes.Phase3Wing.CleanPath

/-! Dilation with distinct budgets for selectors and conditional
comparisons. Only one conditional comparison is added by the box. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Square Matrix AltPort Trit Wire
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32768
variable {d k w n m : ℕ} {T : Rect d k} {δ η : ℝ}
  {s : Plan n w} {c : Board n m} {t : Play c s T η}

theorem shadow (b : Keys t δ) (y : Fin m) (q l : K) :
    Square.Close (2*δ) (t.E y q l*T) (t.G y q l*T) := by
  have m : Square.Close (2*δ) (pick (active (t.Y y 0)) q*T) (active (t.Y y q)*T) := by
    fin_cases q
    · exact (Square.Close.refl _).mono (mul_nonneg (by norm_num) b.nonneg)
    · have a := compl (b.box y 0)
      have e := (b.box y 1).symm
      rw [show phase (c.color y) 1 = opp (phase (c.color y) 0) from
        (show ∀ j, phase j 1 = opp (phase j 0) by decide) _,Play.W,reply,pick_other] at e
      exact (a.trans e).mono (by linarith)
  have u := m.lproj (pick_mul _ (face_proj (t.Y y q) 0) l)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,face_out] at u
  exact u

theorem joint (b : Keys t δ) (x : Fin n) (y : Fin m) (f : y ∈ c.choices x) {h : J}
    (u : key c x ≠ h) (v : live c x h = true) (p i q l : K)
    (g : c.check x y (label (key c x) p i) (box (c.col y) q l) = false) :
    size (t.E y q l*T*t.D x h p i) ≤ 6*η+8*δ := by
  let r := split (c.color y) (label (key c x) p i)
  have a := Refine.loses b x u v (check_live c x y _ _ g) p i (opp r) (diff r).symm
  have z := at_zero a
  have e := z.lproj (face_proj (t.Y y q) (Trit.slot l))
  rw [Matrix.mul_zero,← Matrix.mul_assoc,← Matrix.mul_assoc] at e
  have m := of_zero e
  have w := t.box_test f g
  have d := shrink (shrink w (t.proj x (key c x) p)) (pick_mul _
    (t.proj x h (split h (label (key c x) p 0))) i)
  have k : t.G y q l*T*t.D x h p i =
      t.G y q l*T*t.W x (c.color y) r*t.D x h p i +
      t.G y q l*T*t.W x (c.color y) (opp r)*t.D x h p i := by
    rw [Play.W,Play.W,reply,reply,pick_other,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    abel
  have j := ((Refine.shadow b y q l).rproj (t.proj x (key c x) p)).rproj
    (pick_mul _ (t.proj x h (split h (label (key c x) p 0))) i)
  rw [Matrix.mul_assoc _ _ (pick _ _),Matrix.mul_assoc _ _ (pick _ _)] at j
  apply j.bound.trans
  change size (t.G y q l*T*t.D x h p i) + _ ≤ _
  rw [k]
  rw [Matrix.mul_assoc _ _ (pick _ _)] at d
  exact (add_le_add ((rectHSNorm_add_le _ _ _).trans (add_le_add d m)) le_rfl).trans
    (by linarith)

theorem reduce (b : Keys t δ) (ht : size T = 1) {f : Fin n → J}
    (e : ∀ x, key c x ≠ f x ∧ live c x (f x) = true)
    (x : Fin n) (y : Fin m) (g : y ∈ c.choices x) (a l : I) (z : c.check x y a l = false) :
    (t.strategy ht f).corr y x l a ≤ (6*η+8*δ)^2 := by
  obtain ⟨p,i,rfl⟩ := label_onto (key c x) a
  obtain ⟨q,l,rfl⟩ := box_onto (c.col y) l
  rw [Play.prob]
  exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
    (Refine.joint b x y g (e x).1 (e x).2 p i q l z) 2

theorem simulation (b : Keys t δ) (ht : size T = 1) (h : usable c = true) :
    ∃ (u v : ℕ) (Z : Rect u v), size Z = 1 ∧ Nonempty (Trial c Z (32*(6*η+8*δ))) := by
  choose f hf using Wire.second h
  obtain ⟨u,v,_,_,Z,P,Q,e,hp,hq,g⟩ := Dilate.rectangular (t.strategy ht f)
  have p := t.nonneg
  have n := b.nonneg
  refine ⟨v,u,Zᴴ,by rw [size,rectHSNorm_conjTranspose,e],
    ⟨⟨fun x => ⟨Q x,hq x⟩,fun y => ⟨P y,hp y⟩,by positivity,?_⟩⟩⟩
  intro x y a i j r
  change 32*size (Q x i*Zᴴ*P y j) ≤ _
  rw [Wire.flip ((hp y).adj j) ((hq x).adj i)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  exact (g y x j i).le.trans (Refine.reduce b ht hf x y a i j r)

#print axioms joint
#print axioms simulation
end
end MIPStar.Connes.Phase3Wing.Refine
