import Connes.GapFormal.Terminal

/-! Dinur/paper/hybrid.tex. Explicit role inputs and answer readouts.
The auxiliary output alphabet can be the larger of the two old alphabets. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgePath BridgeJoin BridgeHybrid
open scoped Classical
set_option maxHeartbeats 1500000

/-- Disjoint halves of the first register, in increasing coordinate order (sec:usesquare). -/
def halves (m : ℕ) : Bits (m+m) ≃ Bits m × Bits m where
  toFun x := (fun i => x (Fin.castAdd m i),fun i => x (Fin.natAdd m i))
  invFun z := Fin.append z.1 z.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))

/-- Store one old answer per player. The decoders are applied according to the prompt, so either
alphabet may use the entire capacity (sec:usesquare). -/
structure Reader (D U V : Type) where
  left : D → U
  right : D → V
  sendL : U → D
  sendR : V → D
  readL : ∀ u, left (sendL u) = u
  readR : ∀ v, right (sendR v) = v

variable {U V D C : Type} {m K n : ℕ}

/-- Sufficient capacity for either old answer, with an explicit finite alphabet (sec:usesquare). -/
theorem reader_exists [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
      Fintype.card D = max (Fintype.card U) (Fintype.card V) ∧ Nonempty (Reader D U V) := by
  let q := max (Fintype.card U) (Fintype.card V)
  have h₁ : Fintype.card U ≤ q := le_max_left _ _
  have h₂ : Fintype.card V ≤ q := le_max_right _ _
  have hn := Fintype.card_pos.trans_le h₁
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (h₁.trans_eq (Fintype.card_fin q).symm)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (h₂.trans_eq (Fintype.card_fin q).symm)
  exact ⟨Fin q,inferInstance,⟨⟨0,hn⟩⟩,Fintype.card_fin q,⟨⟨Function.invFun f,Function.invFun g,
    f,g,Function.leftInverse_invFun f.injective,Function.leftInverse_invFun g.injective⟩⟩⟩

/-- Two square registers together with the auxiliary answer for a closed trial (sec:usesquare). -/
abbrev ClosedOut (m : ℕ) (D : Type) := Pair (m+m) × D

/-- The whole hybrid readout used by the existing consistency estimate (sec:usesquare). -/
def hybridBoard (P : Reader D U V) (f : Bits m → Bits m → U → C)
    (g : Bits m → Bits m → V → C) :
    Closed (ClosedOut m D) (ClosedOut m D) (Bits m) (Bits m) U V (Bits (m+m)) (Bits (m+m)) C where
  first s := (halves m s).1
  last t := (halves m t).2
  row1 a := (a.1.1,P.left a.2)
  col1 b := (b.1.1,P.left b.2)
  row2 a := (a.1.2,P.right a.2)
  col2 b := (b.1.2,P.right b.2)
  row4 a := ((halves m a.1.1).1,(halves m a.1.1).2,P.left a.2)
  col4 b := ((halves m b.1.1).1,(halves m b.1.1).2,P.right b.2)
  left := f
  right := g

/-- Disjoint tags for cells 11, 22, 41, 24 and 44 (sec:usesquare). -/
abbrev HybridTag (m : ℕ) (U V C : Type) :=
  Option ((Bits (m+m) × U) ⊕ (Bits (m+m) × V) ⊕ (Bits m × U) ⊕
    (Bits m × V) ⊕ (Bits m × Bits m × C))

variable [DecidableEq C] (P : Reader D U V)
    (f : Bits m → Bits m → U → C) (g : Bits m → Bits m → V → C)

/-- Extra equality at each hybrid edge, including comparison on local copies of both old inputs
in cell 44 (sec:usesquare). -/
def hybridTrial : Trial (Row Unit (Labels K)) (Col Unit) (ClosedOut m D) (ClosedOut m D)
    (HybridTag m U V C) where
  left x y a :=
    let E := hybridBoard P f g
    match x,y with
    | .inl (.inl false),.inr false => some (.inl (E.row1 a))
    | .inl (.inl true),.inr true => some (.inr (.inl (E.row2 a)))
    | .inl (.inr _),.inr false => some (.inr (.inr (.inl (E.hybrid.l4 a))))
    | .inl (.inl true),.inl (.inr _) => some (.inr (.inr (.inr (.inl (E.hybrid.copy2 a)))))
    | .inl (.inr _),.inl (.inr _) => some (.inr (.inr (.inr (.inr (E.left44 a)))))
    | _,_ => none
  right x y b :=
    let E := hybridBoard P f g
    match x,y with
    | .inl (.inl false),.inr false => some (.inl (E.col1 b))
    | .inl (.inl true),.inr true => some (.inr (.inl (E.col2 b)))
    | .inl (.inr _),.inr false => some (.inr (.inr (.inl (E.hybrid.copy1 b))))
    | .inl (.inl true),.inl (.inr _) => some (.inr (.inr (.inr (.inl (E.hybrid.r4 b)))))
    | .inl (.inr _),.inl (.inr _) => some (.inr (.inr (.inr (.inr (E.right44 b)))))
    | _,_ => none
  extra _ _ _ _ := true

/-- Full four-role comparison game (sec:usesquare). -/
abbrev closedTrial [NeZero K] (W : Family (m+m) K n) :=
  refineSquare W Prod.fst Prod.fst (hybridTrial P f g)

#print axioms halves
#print axioms reader_exists
#print axioms closedTrial
end MIPStar.GapFormal.Affine
