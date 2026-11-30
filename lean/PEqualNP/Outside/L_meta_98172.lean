import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98172_aux
open PEqualNP.CircuitLowerBounds

def wG : List Gate :=
  [⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [0, 1]⟩,
   ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [8, 12]⟩]

def wC : Circuit := ⟨wG, 13⟩

def wS : Set ℕ := {w | w ∈ [0, 1, 2, 5, 6, 7, 8]}

theorem wMono : PEqualNP.MetaComplexity.Monotone2 wC := by
  intro g hg
  simp only [wC, wG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wEval : ∀ x : Fin 6 → Bool, wC.eval (List.ofFn x) =
    Nat.testBit 17215830820326006976
      (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0) := by
  decide

theorem wWire : ∀ x : Fin 6 → Bool, (wC.wires (List.ofFn x)).getD 8 false =
    Nat.testBit 17215830820326006976
      (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0) := by
  decide

theorem wCone : ∀ w ∈ wS, (w < 6 → w ≠ 3) ∧
    (6 ≤ w → ∀ g ∈ wC.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ wS) := by
  intro w hw
  change w ∈ [0, 1, 2, 5, 6, 7, 8] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wC, wG, wS]

theorem main : (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 3) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0))) :=
  ⟨wC, 8, wMono, by decide, wEval, by decide, ⟨wS, (by decide : (8 : ℕ) ∈ [0, 1, 2, 5, 6, 7, 8]), wCone⟩, wWire⟩

end PEqualNP.Outside.L_meta_98172_aux

theorem PEqualNP.Outside.L_meta_98172 : (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 3) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0))) :=
  PEqualNP.Outside.L_meta_98172_aux.main
