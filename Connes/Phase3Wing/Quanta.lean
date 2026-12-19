import Connes.Phase3Wing.Compression

/-! Work in squared norm while combining the two rows of the
compression and while recovering the off-diagonal action. -/
namespace MIPStar.Connes.Phase3Wing.Quanta
open Matrix AltPort Square Trit Clip Cross Prism BlockWing
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

section
open Twine (even odd radd lneg eq_opp)
variable {d k : ℕ} {T : Rect d k} {δ α β η : ℝ}
  {p x b : U d} {v u : U k}

theorem recover {Y Z : Rect d k} {a : ℝ}
    (c : Square.Close a Y (-Z)) (e : Square.Close a Y Z) (h : size Y = size Z) :
    size Z ≤ 71/100*a := by
  have para : size (Y+Z)^2 + size (Y-Z)^2 = 2*size Y^2 + 2*size Z^2 := by
    simp only [Energy.gram,conjTranspose_add,conjTranspose_sub,Matrix.mul_add,
      Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,
      Complex.add_re,Complex.sub_re]
    ring
  rw [h] at para
  rw [Square.Close,sub_neg_eq_add] at c
  have n := (rectHSNorm_nonneg _ _).trans c
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  linarith only [para,pow_le_pow_left₀ (rectHSNorm_nonneg _ _) c 2,
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) e 2,sq_nonneg a]

theorem anti (ip : p*p = 1) (s : Slide T α b p true) (m : Slide T β b x false)
    (g : Step η T T b v) (h : Step η T T p u) {z : U k} (r : Step η T T x z)
    (a : Square.Close δ (L x (T+L p T)+L p (L x (T+L p T)))
      (-(L x (T+L p T)+L p (L x (T+L p T))))) :
    Slide T (71/100*(δ/2+4*α+4*β+14*η)) x p true := by
  have u := m.append s h
  have y := s.append m r
  have f := s.append u (r.comp h)
  have i := (even m g).add (even f g)
  rw [← add_L,← radd] at i
  have j := (odd u g).add (odd y g)
  rw [← add_L,← neg_add,← radd] at j
  let Y := L x T + L (p*(x*p)) T
  let Z := L (x*p) T + L (p*x) T
  have bt : Square.Close δ (Y+Z) (-(Y+Z)) := by
    rw [Square.Close] at a ⊢
    unfold Y Z
    simp only [add_L,L_mul] at a ⊢
    convert a using 2
    abel
  have c := eq_opp bt
  have t := c.L b
  rw [lneg] at t
  have e := ((i.symm.trans t).trans j.neg).R v⁻¹
  rw [neg_neg,← R_mul,← R_mul,mul_inv_cancel,R_one,R_one] at e
  have yz : size Y = size Z := by
    have m : Y = L p Z := by
      dsimp only [Y,Z]
      rw [add_L,← L_mul,← L_mul,← mul_assoc p p,ip,one_mul,add_comm]
    rw [m,L,size,rectHSNorm_unitary_mul]
  let bnd := δ/2+4*α+4*β+14*η
  have z := recover (a:=bnd)
    (c.mono (by
      have ba : 0 ≤ α := (rectHSNorm_nonneg _ _).trans s
      have bb : 0 ≤ β := (rectHSNorm_nonneg _ _).trans m
      have bc : 0 ≤ η := (rectHSNorm_nonneg _ _).trans g
      dsimp only [bnd]
      linarith only [ba,bb,bc]))
    (e.mono (by dsimp only [bnd]; linarith only)) yz
  change Square.Close _ (L (x*p) T) (L (-(p*x)) T)
  rw [Square.Close,L_neg,sub_neg_eq_add]
  exact z

end

variable {d k l w : ℕ} {T : Rect d k} {δ a : ℝ} {Q : Clip.Bits w k} {g : Registers T Q δ}
  {X Y : Obs d} {p q s : Pin w} {B S : U d} {V : U k} {F : M d}

theorem join {U V : M d} {A B : Rect d k} (p : IsStarProjection U)
    (r : U*V = 0) (u : Square.Close a (U*A) 0) (v : Square.Close a (V*B) 0) :
    Square.Close (142/100*a) (U*A+V*B) 0 := by
  have e : (U*A)ᴴ*(V*B) = 0 := by
    rw [conjTranspose_mul,p.isSelfAdjoint.isHermitian.eq,Matrix.mul_assoc,← Matrix.mul_assoc U V,
      r,Matrix.zero_mul,Matrix.mul_zero]
  have f : (V*B)ᴴ*(U*A) = 0 := by
    rw [← conjTranspose_conjTranspose (U*A),← conjTranspose_mul,e,conjTranspose_zero]
  have g : size (U*A+V*B)^2 = size (U*A)^2+size (V*B)^2 := by
    rw [Energy.gram,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,e,f,
      add_zero,zero_add,trace_add,Complex.add_re,← Energy.gram,← Energy.gram]
  rw [Square.Close,sub_zero] at u v ⊢
  have n := (rectHSNorm_nonneg _ _).trans u
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  linarith only [g,pow_le_pow_left₀ (rectHSNorm_nonneg _ _) u 2,
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) v 2,sq_nonneg a]

theorem control (g : Registers T Q δ)
    (h : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (k : Square.Close (3*δ) (active Y*T) (T*Clip.read Q s))
    (c : Clash T (seen X 0) (seen X 1) (seen Y 0) (seen Y 1) δ)
    (u : Slide T a (g.u q) (g.u s) true) :
    Square.Close (71/100*a+4300*δ) (active X * L (g.u s) (active X*T)) 0 := by
  have x := port h (Clip.proj Q _) (Clip.proj Q _)
  have y := x.swap
  rw [← read_flip] at y
  have f := aligned g q x
  have b := aligned g (flip q) y
  have r : Slide T a (g.u (flip q)) (g.u s) true := by
    rw [Registers.flipped]
    exact slide_bits true false u
  have d₀ := Balance.diagonal f u (g.mirrored s)
  have d₁ := Balance.diagonal b r (g.mirrored s)
  have k' := key_act g s k
  have j₀ := middle b.toSlot f.proj (seen_proj Y 1) c.fj c.hg
  have j₁ := middle f.toSlot b.proj (seen_proj Y 0) c.gh c.jf
  have m₀ := mixed b.toSlot f.proj (X.ok.orth 0 1 (by decide)) (seen_sum Y 0) k' j₀
  have m₁ := mixed f.toSlot b.proj (X.ok.orth 1 0 (by decide)) (seen_sum Y 1) k' j₁
  have u := d₀.add m₀
  have v := m₁.add d₁
  rw [zero_add,← Matrix.mul_add] at u v
  rw [add_comm (2262*δ)] at v
  have z := join (V:=seen X 1) f.proj (X.ok.orth 0 1 (by decide)) u v
  rw [← Matrix.add_mul (seen X 0) (seen X 1),← add_L,
    ← Matrix.add_mul (seen X 0) (seen X 1)] at z
  exact z.mono (by linarith only [g.nonneg])

theorem collapse (g : Registers T Q δ)
    (h : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (k : Square.Close (3*δ) (active Y*T) (T*Clip.read Q s))
    (c : Clash T (seen X 0) (seen X 1) (seen Y 0) (seen Y 1) δ)
    (u : Slide T (a) (g.u q) (g.u s) true) :
    Vanishes T (568/100*a+36048*δ) (g.u p) (g.u s) := by
  have b := factor (factor (Quanta.control g h k c u))
  rw [zero_add,zero_add,← patch_sign (active_proj X)] at b
  have z := (patch_move (key_act g p h.key) (g.mirrored s) (g.mirrored p)).trans b
  have t := z.neg.symm
  rw [neg_zero] at t
  exact (z.trans t).mono (by linarith only)

variable {schema : Scheme l w} {f : Plan l w} {Z : Fin l → Obs d} {n m : ℕ}

theorem vanish (h : Scope schema f n g Z)
    (y : Fin w) (i j : Fin l) (p q u : Pin w)
    (t : f y = Lens.pair i j 0 0 (m+1))
    (e : (schema i).key = p) (b : (schema j).key = u) (c : q ∈ (cut schema f n i).tests)
    (d : Slide T a (g.u q) (g.u u) true) :
    Vanishes T (568/100*a+36048*δ) (g.u p) (g.u u) := by
  subst p
  subst u
  exact Quanta.collapse g ((h.raw i).tests _ c) (h.raw j).key (h.opposed y i j m t) d

#print axioms anti
#print axioms vanish
end
end MIPStar.Connes.Phase3Wing.Quanta
