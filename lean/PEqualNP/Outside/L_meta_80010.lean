import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80010 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29741942545 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [17, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [12, 19]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [22, 4]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [25, 16]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩], 29⟩, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
