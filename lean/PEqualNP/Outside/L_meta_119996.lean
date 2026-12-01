import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_119996 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160868 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [9, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [2, 1]⟩,
    ⟨.or, [7, 14]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [16, 17]⟩,
    ⟨.or, [18, 19]⟩], 20⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
