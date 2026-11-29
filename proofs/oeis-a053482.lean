import OMAStatements.S_oeis_a053482
import Mathlib

open OMA.S_oeis_a053482

/-- `b c n = ∑ C(n,k) k! c^k`, which satisfies `b c (n+1) = c (n+1) b c n + 1`. -/
def OMA.a053482_b (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (k.factorial : ℤ) * c ^ k

theorem OMA.a053482_bsucc (c : ℤ) (n : ℕ) :
    OMA.a053482_b c (n + 1) = c * ((n : ℤ) + 1) * OMA.a053482_b c n + 1 := by
  unfold OMA.a053482_b
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.factorial_zero, pow_zero, Nat.cast_one, mul_one]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have h := Nat.add_one_mul_choose_eq n k
  have hz : ((n + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1) = ((n : ℤ) + 1) * (n.choose k : ℤ) := by
    exact_mod_cast h.symm
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  linear_combination ((k.factorial : ℤ) * c ^ k * c) * hz

theorem OMA.a053482_eq (n : ℕ) : a n = 2 * OMA.a053482_b 2 n - OMA.a053482_b 1 n := by
  unfold a OMA.a053482_b
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, pow_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a053482.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have s1 : m + 3 - 1 = m + 2 := by omega
  have s2 : m + 3 - 2 = m + 1 := by omega
  have s3 : m + 3 - 3 = m := by omega
  rw [s1, s2, s3, OMA.a053482_eq, OMA.a053482_eq, OMA.a053482_eq, OMA.a053482_eq]
  have u3 := OMA.a053482_bsucc 2 (m + 2)
  have u2 := OMA.a053482_bsucc 2 (m + 1)
  have u1 := OMA.a053482_bsucc 2 m
  have v3 := OMA.a053482_bsucc 1 (m + 2)
  have v2 := OMA.a053482_bsucc 1 (m + 1)
  have v1 := OMA.a053482_bsucc 1 m
  rw [show m + 2 + 1 = m + 3 by ring] at u3 v3
  rw [show m + 1 + 1 = m + 2 by ring] at u2 v2
  rw [u3, u2, u1, v3, v2, v1]
  push_cast
  ring
