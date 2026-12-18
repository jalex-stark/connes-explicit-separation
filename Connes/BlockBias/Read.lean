module

public import Connes.Arch.Read
public import Connes.ClipSound
public import Connes.Pack.Perfect
public import Connes.Sync.Main

@[expose] public section
/-! Adapt the six-copy reading to allow a change in the source and
target dimensions before the six copies are formed. -/
namespace MIPStar.Connes.BlockBias

open Square ThomGame.Analysis Matrix Crown Arch
noncomputable section
variable {n m d k b r w : ℕ} {T : Rect d k} {c : Board n m} {ε C : ℝ}

def Reading (c : Board n m) (C : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ} (s : Trial c T ε), 1/8 ≤ size s.Z →
    ∃ (a b : ℕ) (Z : Rect a b) (u : Fin 27 → U a) (v : Fin 27 → U b), 1/8 ≤ size Z ∧
      (∀ i, Step (C*ε) Z Z (u i) (v i)) ∧
      ∀ i : Fin 41, AtVec Z (1024*(C*ε)) (read u (words i)) (target (-1) i)

def Seeding (c : Board n m) (C : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ} (s : Trial c T ε), 1/8 ≤ size s.Z →
    ∃ (a b : ℕ) (Z : Rect a b) (u : Fin 48 → U a) (v : Fin 48 → U b), 1/8 ≤ size Z ∧
      (∀ i, Step (C*ε) Z Z (u i) (v i)) ∧ Seed (Crest.Bound Z (C*ε) 48) u (-1)

theorem converted (q : Seeding c C) (p : 0 ≤ C) : Reading c (64*C) := by
  intro d k T ε s b
  obtain ⟨d₁,k₁,Z,u,v,bZ,h,g⟩ := q s b
  have z := mul_nonneg p s.pos
  have w : 0 ≤ 8*(2*(C*ε)) := by positivity
  have q : 0 ≤ 2*(C*ε) := by positivity
  have t := fun i => Crest.moves (Narrow.match_lift (match_lift h z) q i)
  have e := Narrow.lifted q (lifted z g)
  rw [show 64*C*ε = 4*(8*(2*(C*ε))) by ring]
  refine ⟨_,_,_,_,_,bZ.trans ((state_ge _).trans (Narrow.state_ge _)),Crest.mirrors t w,?_⟩
  intro i
  have l := Crest.recover t e w i
  rw [Crest.Bound,Nat.cast_ofNat] at l
  rwa [← mul_assoc,show (1024:ℝ)*4 = 4096 by norm_num]

theorem read_witness (s : Trial c T ε) (p : Reading c C) (ht : size T = 1)
    (hε : 256*ε ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (g : 8192*(C*ε) ≤ θ) :
    Witness θ := by
  obtain ⟨_,_,Z,u,v,z,h,f⟩ := p s (s.frame.origin ht hε)
  have w : 0 < size Z := by linarith only [z]
  let a : ℂ := ((size Z)⁻¹ : ℝ)
  have j : ‖a‖ = (size Z)⁻¹ := by
    rw [show a = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w)]
  have l : ‖a‖ ≤ 8 := by
    rw [j, inv_le_iff_one_le_mul₀ w]
    linarith only [z]
  have y : ‖a‖ * (1024*(C*ε)) ≤ θ :=
    (mul_le_mul_of_nonneg_left (show 1024*(C*ε) ≤ θ/8 by linarith only [g])
      (norm_nonneg a)).trans (by linarith only [mul_le_mul_of_nonneg_right l hθ])
  refine ⟨_,_,a • Z,u,v,?_,?_,?_⟩
  · rw [rectHSNorm_smul,j]
    exact inv_mul_cancel₀ w.ne'
  · intro i
    exact ((h i).scale a).mono (by linarith only [y,hθ])
  · intro i
    rw [Matrix.sub_mul]
    exact ((f i).scale a).mono y

theorem read_at (s : Trial c T ε) (hp : Reading c C) (hc : C ≤ 2^b)
    (ht : size T = 1) (hε : ε ≤ tiny (r+(b+13))) : Witness (tiny r) := by
  have u : 256*ε ≤ 1 := by
    rw [show (256:ℝ) = 2^8 by norm_num]
    exact (mul_le_mul_of_nonneg_left hε (by positivity)).trans
      ((tiny_mul (k := 0) (by omega)).trans (tiny_one 0))
  apply read_witness s hp ht u (tiny_pos _).le
  have v := mul_le_mul hc hε s.pos (by positivity)
  apply (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 8192 by norm_num)).trans
  rw [← mul_assoc,show (8192:ℝ) = 2^13 by norm_num,← pow_add]
  exact tiny_mul (by omega)

theorem precise (hp : Reading c C) (hc : C ≤ 2^b) (hw : c.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny r)) : c.game.qValue ≤ 1 - tiny (Board.lossBits r b w) := by
  apply c.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hp',hq,e⟩ := Dilate.rectangular S
  let a := r+(b+13)+5
  have v : Board.lossBits r b w = a*2+w := by unfold Board.lossBits a; omega
  rw [v] at h
  apply g
  apply BlockBias.read_at (ε := 32*tiny a) (T := T) _ hp hc ht
  · rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)
  refine ⟨fun x => ⟨P x,hp' x⟩,fun y => ⟨Q y,hq y⟩,
    mul_nonneg (by norm_num) (tiny_pos _).le,?_⟩
  intro x y f i j z
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply to_amplitude (w := w) (rectHSNorm_nonneg _ _)
  apply (e x y i j).le.trans
  apply (Board.one_event S.corr_isProb x y f i j z).trans
  refine mul_le_mul ?_ (sub_le_comm.mp h.le)
    (sub_nonneg.mpr (c.played.winProb_le_one S.corr_isProb)) (by positivity)
  rw [Board.total]
  exact_mod_cast hw

#print axioms converted
#print axioms read_at
#print axioms precise

end
end MIPStar.Connes.BlockBias
