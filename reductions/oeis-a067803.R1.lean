import OMAStatements.S_oeis_a067803

/-!
# Reduction of A067803 (`σ(n) = σ(n+1) + n` forces `n` even)

For odd `n` the number `n + 1` is even, so `σ(n+1) ≥ (n+1) + (n+1)/2`, and when
`4 ∣ n + 1` even `σ(n+1) ≥ (n+1)(1 + 1/2 + 1/4)`. Hence an odd solution has
`2 σ(n) ≥ 5n + 3`, and `4 σ(n) ≥ 11n + 7` when `n ≡ 3 (mod 4)`: every odd `n` of smaller
abundancy is excluded. The two residue classes of odd `n` with large abundancy remain.
-/

namespace OMA.R_oeis_a067803_R1

open ArithmeticFunction

/-- Odd `n ≡ 1 (mod 4)` with `2σ(n) ≥ 5n + 3` are not solutions. -/
def H1 : Prop := ∀ n : ℕ, Odd n → n % 4 = 1 → 5 * n + 3 ≤ 2 * sigma 1 n →
    sigma 1 n ≠ sigma 1 (n + 1) + n

/-- Odd `n ≡ 3 (mod 4)` with `4σ(n) ≥ 11n + 7` are not solutions. -/
def H2 : Prop := ∀ n : ℕ, Odd n → n % 4 = 3 → 11 * n + 7 ≤ 4 * sigma 1 n →
    sigma 1 n ≠ sigma 1 (n + 1) + n

theorem sig_two (t : ℕ) (ht : 0 < t) : 3 * (2 * t) ≤ 2 * sigma 1 (2 * t) := by
  rw [sigma_one_apply]
  have hsub : ({t, 2 * t} : Finset ℕ) ⊆ (2 * t).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨Dvd.intro_left 2 rfl, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have h := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_pair (by omega)] at h
  omega

theorem sig_four (t : ℕ) (ht : 0 < t) : 7 * (4 * t) ≤ 4 * sigma 1 (4 * t) := by
  rw [sigma_one_apply]
  have hsub : ({t, 2 * t, 4 * t} : Finset ℕ) ⊆ (4 * t).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨Dvd.intro_left 4 rfl, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨⟨2, by ring⟩, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have h := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067803.main := by
  intro h1 h2 n hn h
  by_contra hev
  have ho : Odd n := Nat.not_even_iff_odd.mp hev
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp ho
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h4 | h4
  · obtain ⟨t, ht⟩ : ∃ t, n + 1 = 2 * t := ⟨(n + 1) / 2, by omega⟩
    have hs := sig_two t (by omega)
    rw [← ht] at hs
    exact h1 n ho h4 (by omega) h
  · obtain ⟨t, ht⟩ : ∃ t, n + 1 = 4 * t := ⟨(n + 1) / 4, by omega⟩
    have hs := sig_four t (by omega)
    rw [← ht] at hs
    exact h2 n ho h4 (by omega) h

end OMA.R_oeis_a067803_R1
