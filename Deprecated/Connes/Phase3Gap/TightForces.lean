import Deprecated.Connes.Phase3Gap.TightTurn
import Connes.SaberSeal
import Connes.Weft.Equal
import Deprecated.Connes.BlockBias.Read
import Deprecated.Connes.Sail.Pulse

/-! Reuse the sequential Kraus strategy and its exact dilation from
Weft.Derive. For a moved question, exchanging the two readouts costs
3ε/16 and the bit test costs ε/16. Thus the recovered trial needs
8ε, at any scale, including rectangular states. -/
namespace MIPStar.Connes.Phase3Gap.Tight
open Square Matrix Crown Weft
open Win (sign)
open scoped ComplexOrder
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {T : Rect d k} {ε C : ℝ}
set_option maxHeartbeats 900000

theorem reverseBits (u : Weft.Trial (s.board c) T ε) (i : Fin t) (a : I) :
    let r := s.moved i
    Square.Close (3*ε/16) (readBit u.P r.last a * readBit u.P r.first a * T)
      (readBit u.P r.first a * readBit u.P r.last a * T) := by
  refine change_order (Q := u.Q (Fin.natAdd m i)) u.pos ?_ ?_ _ _
  · intro x y p
    refine u.test _ _ (s.used c _ i (by simp [Layout.uses])) x y ?_
    rw [s.sent]
    simp [MyRow.test,Face.test,p]
  · intro x y p
    refine u.test _ _ (s.used c _ i (by simp [Layout.uses])) x y ?_
    rw [s.sent]
    simp [MyRow.test,Face.test,p]

theorem rejection (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (i : Fin t) {y : Fin m} {a b : I} (e : c.check (s.moved i).old y a b = false) :
    size (Weft.step (s.moved i) u.P a*T*(u.Q (Fin.castAdd t y)).P b) ≤ ε/4 := by
  obtain ⟨r,_,f,z,touched⟩ := g.rows i
  rcases touched _ _ (active r e) with q|q
  · have v := restrict_factor (Weft.transfer u _ r e f q) (read_proj u.P (s.moved i).last a)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at v
    exact v.trans (by linarith only [u.pos])
  · have v := restrict_factor (Weft.transfer u _ r e z q) (read_proj u.P (s.moved i).first a)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at v
    have d := ((reverseBits u i a).rproj ((u.Q (Fin.castAdd t y)).proj b)).bound
    exact d.trans (by linarith only [v,u.pos])

theorem apply_bound (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (x : Fin l ⊕ Fin t) {y : Fin m} (h : y ∈ c.choices (s.source x))
    {a b : I} (w : c.check (s.source x) y a b = false) :
    size (operator s u.P x a * T * (u.Q (Fin.castAdd t y)).P b) ≤ ε/4 := by
  cases x with
  | inl x =>
    have e := u.test _ _ (s.known c x y h) a b ((s.compare c x y h a b).trans w)
    change size ((u.P x).P a * T * (u.Q (Fin.castAdd t y)).P b) ≤ _
    linarith only [u.pos,e]
  | inr i => exact rejection g u i w

theorem event_bound (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (h : y ∈ c.choices x)
    (a b : I) (w : c.check x y a b = false) :
    (Weft.strategy g u ht).corr x y a b ≤ (ε/4)^2 := by
  have e := Dilate.rect_probability (operator s u.P (s.restore x) a)
    ((u.Q (Fin.castAdd t y)).P b)ᵀ (Trit.vec T)
  rw [transpose_transpose,show Dilate.rect (Trit.vec T) = T from rfl] at e
  refine e.symm.le.trans (pow_le_pow_left₀ (AltPort.rectHSNorm_nonneg _ _) ?_ _)
  exact apply_bound g u _ (by rw [g.covers]; exact h) (by rw [g.covers]; exact w)

theorem recover (g : s.Valid c) (u : Weft.Trial (s.board c) T ε) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Square.Trial c Y (2^3*ε)) := by
  obtain ⟨D,K,_,_,Y,P,Q,e,hp,hq,r⟩ := Dilate.rectangular (Weft.strategy g u ht)
  have p := u.pos
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y h i j z
  have v : size (P x i*Y*Q y j) ≤ ε/4 := by
    apply (sq_le_sq₀ (AltPort.rectHSNorm_nonneg _ _) (by positivity)).mp
    exact (r x y i j).le.trans (event_bound g u ht _ _ h _ _ z)
  exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 32)).trans (by linarith)

theorem arch (g : s.Valid c) {b : ℕ} (p : Arch.Reading c C) (h : C ≤ 2^b) :
    Forces (s.board c) (b+3) := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := recover g u ht
  apply Arch.read_at q p h w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

theorem bias (g : s.Valid c) {b : ℕ} (p : BlockBias.Reading c C) (h : C ≤ 2^b) :
    Forces (s.board c) (b+3) := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := recover g u ht
  apply BlockBias.read_at q p h w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

theorem braid {l t : ℕ} {s : Layout 51 l t} (g : s.Valid Braid.Frame.table) :
    Forces (s.board Braid.Frame.table) 31 :=
  arch g (b:=28) Braid.Frame.canRead (by norm_num)

theorem saber {l t : ℕ} {s : Layout 50 l t} (g : s.Valid Saber.table) :
    Forces (s.board Saber.table) 56 :=
  bias g (b:=53) Saber.canRead (by norm_num)

end
end MIPStar.Connes.Phase3Gap.Tight
