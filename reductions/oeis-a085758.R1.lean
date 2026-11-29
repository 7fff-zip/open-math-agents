import OMAStatements.S_oeis_a085758

/-!
# Reduction of A085758 (Carmichael's totient conjecture for even values)

Let `x` be the unique solution of `φ(x) = 2m`. Then `x` is divisible by `36`:
* `x` is even, since otherwise `φ(2x) = φ(x)`;
* `x = 2u` with `u` even, since otherwise `φ(u) = φ(2u)`;
* `3 ∣ x`, since otherwise for `x = 4v` we get `φ(6v) = 2φ(2v) = φ(4v)`;
* `9 ∣ x`, since otherwise for `x = 12w` with `3 ∤ w` we get `φ(8w) = 2φ(4w) = φ(12w)`.
The multiples of `36` are split by whether `49` divides them.
-/

namespace OMA.R_oeis_a085758_R1

/-- A multiple of `36` not divisible by `49` is not the only solution. -/
def H1 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 36 ∣ x → ¬ 49 ∣ x →
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

/-- A multiple of `36 * 49` is not the only solution. -/
def H2 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x →
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085758.main := by
  intro h1 h2 ⟨m, x, hx, hφ, huniq⟩
  -- `x` is even
  have hx2 : 2 ∣ x := by
    by_contra h
    have hcop : Nat.Coprime 2 x := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h
    have := huniq (2 * x) (by omega) (by rw [Nat.totient_mul hcop, Nat.totient_two, one_mul, hφ])
    omega
  obtain ⟨u, rfl⟩ := hx2
  -- `u` is even
  have hu2 : 2 ∣ u := by
    by_contra h
    have hcop : Nat.Coprime 2 u := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h
    have := huniq u (by omega)
      (by rw [← hφ, Nat.totient_mul hcop, Nat.totient_two, one_mul])
    omega
  obtain ⟨v, rfl⟩ := hu2
  -- `3 ∣ x`
  have h3 : 3 ∣ v := by
    by_contra h
    have hcop : Nat.Coprime 3 (2 * v) := by
      apply Nat.Coprime.mul_right
      · norm_num
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h
    have e1 : Nat.totient (3 * (2 * v)) = 2 * Nat.totient (2 * v) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
    have e2 : Nat.totient (2 * (2 * v)) = 2 * Nat.totient (2 * v) :=
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 v)
    have := huniq (3 * (2 * v)) (by omega) (by rw [e1, ← e2, hφ])
    omega
  obtain ⟨w, rfl⟩ := h3
  -- `9 ∣ x`
  have h9 : 3 ∣ w := by
    by_contra h
    have hcop : Nat.Coprime 3 (4 * w) := by
      apply Nat.Coprime.mul_right
      · norm_num
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h
    have e1 : Nat.totient (2 * (2 * (3 * w))) = 2 * Nat.totient (4 * w) := by
      rw [show 2 * (2 * (3 * w)) = 3 * (4 * w) by ring, Nat.totient_mul hcop,
        Nat.totient_prime Nat.prime_three]
    have e2 : Nat.totient (2 * (4 * w)) = 2 * Nat.totient (4 * w) :=
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨2 * w, by ring⟩
    have := huniq (2 * (4 * w)) (by omega) (by rw [e2, ← e1, hφ])
    omega
  obtain ⟨z, rfl⟩ := h9
  have h36 : 36 ∣ 2 * (2 * (3 * (3 * z))) := ⟨z, by ring⟩
  by_cases h49 : 49 ∣ 2 * (2 * (3 * (3 * z)))
  · have h1764 : 1764 ∣ 2 * (2 * (3 * (3 * z))) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 36 49) h36 h49
    obtain ⟨y, hy, hyφ, hne⟩ := h2 m _ hx hφ h1764
    exact hne (huniq y hy hyφ)
  · obtain ⟨y, hy, hyφ, hne⟩ := h1 m _ hx hφ h36 h49
    exact hne (huniq y hy hyφ)

end OMA.R_oeis_a085758_R1
