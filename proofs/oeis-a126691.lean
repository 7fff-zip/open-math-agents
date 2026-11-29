import OMAStatements.S_oeis_a126691
import Mathlib

namespace OMA_A126691_Proof

-- The characterization on the bounded range p < 100, checked by the kernel.
set_option maxRecDepth 20000 in
theorem bounded : ∀ p < 100, (p.Prime ∧ (100 - p).Prime ↔
    p ∈ ({3, 11, 17, 29, 41, 47, 53, 59, 71, 83, 89, 97} : Finset ℕ)) := by
  decide +kernel

end OMA_A126691_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a126691.main := by
  intro p
  by_cases hp : p < 100
  · exact OMA_A126691_Proof.bounded p hp
  · have h0 : 100 - p = 0 := by omega
    constructor
    · rintro ⟨-, h⟩
      rw [h0] at h
      exact absurd h Nat.not_prime_zero
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
