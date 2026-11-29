import OMAStatements.S_oeis_a210467
import Mathlib

open OMA.S_oeis_a210467

namespace A210467Aux

theorem p32_zero : p32 0 = 2 := by
  unfold p32
  rw [Nat.nth_zero]
  apply le_antisymm
  · exact Nat.sInf_le ⟨Nat.prime_two, rfl⟩
  · exact le_csInf ⟨2, Nat.prime_two, rfl⟩ fun p hp => hp.1.two_le

theorem p32_one : p32 1 = 5 := by
  have h5 : P32 5 := ⟨by norm_num, rfl⟩
  have hc : Nat.count P32 5 = 1 := by decide
  unfold p32
  rw [← hc]
  exact Nat.nth_count h5

theorem a_two : a 2 = 2 := by
  have h0 : 0 ∈ {m : ℕ | cnt (p32 m * 2) (p32 (m + 1) * 2) = 1} := by
    show cnt (p32 0 * 2) (p32 (0 + 1) * 2) = 1
    rw [p32_zero, p32_one]
    decide
  unfold a
  rw [Nat.sInf_eq_zero.mpr (Or.inl h0), p32_zero]

theorem nextPrime_two : nextPrime 2 = 3 := by
  unfold nextPrime
  apply le_antisymm
  · exact Nat.sInf_le ⟨Nat.prime_three, by norm_num⟩
  · exact le_csInf ⟨3, Nat.prime_three, by norm_num⟩ fun q hq => hq.2

end A210467Aux

open A210467Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210467.main) := by
  intro h
  have h2 := h.1 2 le_rfl
  rw [a_two, nextPrime_two] at h2
  omega
