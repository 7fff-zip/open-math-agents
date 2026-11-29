import OMAStatements.S_mo_397234
import Mathlib

-- Disproof of mo-397234 (finite orbits of the binary-to-Zeckendorf bijection, OEIS A048680)
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- 115544 = 11100001101011000 in binary. The substitution gives the word
-- 101010000010100100101000 (24 letters, final 0 removed), whose ones carry the Fibonacci
-- weights 75025, 28657, 10946, 610, 233, 55, 13 and 5. These add up to 115544, so 115544 is a
-- fixed point of the bijection and its orbit is finite, but it is not on the listed orbits.
-- Other finite orbits found by search: the 3-cycle 7334, 10521, 8625 and a 7-cycle through 1046836.

namespace OMA.P_mo_397234

open OMA.S_mo_397234

/-- The asker's own example, as a check on the reading of the definition. -/
theorem phi_13 : φ 13 = 19 := by decide +kernel

/-- A fixed point outside the listed orbits. -/
theorem phi_fix : φ 115544 = 115544 := by decide +kernel

/-- The 3-cycle 7334, 10521, 8625. -/
theorem phi_cycle3 : φ 7334 = 10521 ∧ φ 10521 = 8625 ∧ φ 8625 = 7334 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end OMA.P_mo_397234

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397234.main) := by
  intro h
  have hmem : (115544 : ℕ) ∈ {n : ℕ | 0 < n ∧ ∃ k, 0 < k ∧ OMA.S_mo_397234.φ^[k] n = n} :=
    ⟨by norm_num, 1, one_pos, by simpa using OMA.P_mo_397234.phi_fix⟩
  have h2 := (Set.ext_iff.mp h 115544).mp hmem
  simp at h2
