module

public import Connes.WireStrategy

@[expose] public section
/-! WIRE §4. Take the adjoint after dilation to undo the interchange
of players. The proof only requires the choice of a second live matching. -/
namespace MIPStar.Connes.Wire

open Matrix Square ThomGame.Analysis Crown
noncomputable section

variable {n m d k w r b l : ℕ} {δ C : ℝ} {T : Rect d k} {c : Board n m} {s : Plan n w}

theorem flip {U : M d} {V : M k} (hu : Uᴴ = U) (hv : Vᴴ = V) (T : Rect d k) :
    size (V*Tᴴ*U) = size (U*T*V) := by
  rw [size,size,← rectHSNorm_conjTranspose 1 (U*T*V),
    conjTranspose_mul,conjTranspose_mul,hu,hv,Matrix.mul_assoc]

theorem simulation (t : Play c s T δ) (ht : size T = 1) (h : usable c = true) :
    ∃ (u v : ℕ) (Z : Rect u v), size Z = 1 ∧ Nonempty (Trial c Z (32*(25*δ))) := by
  choose f hf using second h
  obtain ⟨u,v,_,_,Z,P,Q,e,hp,hq,g⟩ := Dilate.rectangular (t.strategy ht f)
  have p := t.nonneg
  refine ⟨v,u,Zᴴ,by rw [size,rectHSNorm_conjTranspose,e],
    ⟨⟨fun x => ⟨Q x,hq x⟩,fun y => ⟨P y,hp y⟩,by positivity,?_⟩⟩⟩
  intro x y a i j r
  change 32*size (Q x i*Zᴴ*P y j) ≤ _
  rw [flip ((hp y).adj j) ((hq x).adj i)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  exact (g y x j i).le.trans (t.reduce ht hf x y a i j r)

def bits (r b l : ℕ) := (r+(b+13)+10)*2+l

/-- Full finite-dimensional upper bound, allowing arbitrary pin identifications. -/
theorem sound (h : usable c = true) (hp : CanRead c C) (hc : C ≤ 2^b)
    (hw : (spec c s).pairs.length ≤ 2^l) (g : ¬ Witness (tiny r)) :
    (game c s).qValue ≤ 1 - tiny (bits r b l) := by
  apply (spec c s).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! t
  obtain ⟨a,k,T,ht,⟨p⟩⟩ := from_loss (a := r+(b+13)+10) S hw (sub_le_comm.mp t.le)
  obtain ⟨u,v,Z,e,⟨q⟩⟩ := simulation p ht h
  apply g (at_precision q hp hc e _)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show (32:ℝ)*25 ≤ 2^10 by norm_num)
    (tiny_pos _).le).trans (tiny_mul (by omega))

#print axioms simulation
#print axioms sound

end
end MIPStar.Connes.Wire
