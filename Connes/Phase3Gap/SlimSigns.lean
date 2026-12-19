import Connes.Phase3Gap.Slim

/-! Codes 0–3 carry only the magic square answer. A live site gets
three further codes for the other possible answers to the payload. -/
namespace MIPStar.Connes.Phase3Gap.Slim
open Tradeoff.Single (Reply SlotA)
open Square
variable {q l n : ℕ} [NeZero l]

def active (u : SlotA q → Option (Fin n)) (x : Fin q) : List I :=
  [0,1,2,3].filter fun a => (u (x,a)).isSome

def codec (l : ℕ) [NeZero l] (u : SlotA q → Option (Fin n)) : Codec q l where
  encode x v :=
    let a := v.1.val
    let b := v.2.val
    let t := if b = 0 ∨ (u (x,v.1)).isSome = false
      then a else 4 + 3 * (active u x).idxOf v.1 + (b-1)
    ⟨t % l, Nat.mod_lt _ (NeZero.pos _)⟩
  decode x y :=
    if h : y.val < 4 then (⟨y.val,h⟩,0) else
      ((active u x).getD ((y.val-4)/3) 0, ⟨(y.val-4)%3 + 1, by omega⟩)

end MIPStar.Connes.Phase3Gap.Slim
