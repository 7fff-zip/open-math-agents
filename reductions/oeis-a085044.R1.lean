import OMAStatements.S_oeis_a085044

-- Reduction oeis-a085044.R1 of A085044: Smallest number k such that tau(n) +tau(k) =tau(n+k), or 0 if no such number exists.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `τ` for the number of divisors. Key lemma (`lift`): if `τ d + τ c = τ (d + c)` and `m` is
coprime to `d`, `c` and `d + c`, then by multiplicativity of `τ` the number `k = c m` works for
`n = d m`, since `τ (d m) + τ (c m) = (τ d + τ c) τ m = τ (d + c) τ m = τ ((d + c) m)`.

Proved here:
* every odd `n` (seed `d = c = 1`: `1 + 1 = τ 2`), with `k = n`;
* every `n = 2 m` with `m` coprime to `30` (seed `d = 2`, `c = 10`: `2 + 4 = τ 12`), with `k = 5 n`;
* every `n = 4 m` with `m` coprime to `6` (seed `d = 4`, `c = 32`: `3 + 6 = τ 36`), with `k = 8 n`.

Left open:
* H1: `n ≡ 2 (mod 4)` with `3 ∣ n` or `5 ∣ n`;
* H2: `n ≡ 4 (mod 8)` with `3 ∣ n`;
* H3: `8 ∣ n`.
-/

namespace OMA.R_oeis_a085044_R1

/-- `n ≡ 2 (mod 4)` and `n` divisible by `3` or `5`. -/
def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → (3 ∣ n ∨ 5 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `n ≡ 4 (mod 8)` and `n` divisible by `3`. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- Positive multiples of `8`. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → 8 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- Lifting a seed solution `(d, c)` along a multiplier `m` coprime to `d`, `c`, `d + c`. -/
lemma lift (d c m : ℕ) (hd : Nat.Coprime d m) (hc : Nat.Coprime c m)
    (hdc : Nat.Coprime (d + c) m)
    (h : d.divisors.card + c.divisors.card = (d + c).divisors.card) :
    (d * m).divisors.card + (c * m).divisors.card = (d * m + c * m).divisors.card := by
  rw [← add_mul, Nat.Coprime.card_divisors_mul hd, Nat.Coprime.card_divisors_mul hc,
    Nat.Coprime.card_divisors_mul hdc, ← add_mul, h]

lemma cop (p m : ℕ) (hp : p.Prime) (h : ¬ p ∣ m) : Nat.Coprime p m :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a085044.main := by
  intro h1 h2 h3 n hn
  by_cases ho : n % 2 = 1
  · -- odd `n`: `k = n`
    have c2 : Nat.Coprime 2 n := cop 2 n Nat.prime_two (by omega)
    refine ⟨n, hn, ?_⟩
    have := lift 1 1 n (Nat.coprime_one_left n) (Nat.coprime_one_left n) c2 (by decide)
    simp only [one_mul] at this
    exact this
  by_cases h4 : n % 4 = 2
  · by_cases h35 : 3 ∣ n ∨ 5 ∣ n
    · exact h1 n h4 h35
    · rw [not_or] at h35
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have c2 : Nat.Coprime 2 m := cop 2 m Nat.prime_two (by omega)
      have c3 : Nat.Coprime 3 m := cop 3 m Nat.prime_three (fun h => h35.1 (Dvd.dvd.mul_left h 2))
      have c5 : Nat.Coprime 5 m := cop 5 m Nat.prime_five (fun h => h35.2 (Dvd.dvd.mul_left h 2))
      have c10 : Nat.Coprime 10 m := Nat.Coprime.mul_left c2 c5
      have c12 : Nat.Coprime (2 + 10) m := Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 c2) c3
      exact ⟨10 * m, by omega, lift 2 10 m c2 c10 c12 (by decide)⟩
  by_cases h8 : n % 8 = 4
  · by_cases h3' : 3 ∣ n
    · exact h2 n h8 h3'
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have c2 : Nat.Coprime 2 m := cop 2 m Nat.prime_two (by omega)
      have c3 : Nat.Coprime 3 m := cop 3 m Nat.prime_three (fun h => h3' (Dvd.dvd.mul_left h 4))
      have c4 : Nat.Coprime 4 m := Nat.Coprime.mul_left c2 c2
      have c32 : Nat.Coprime 32 m :=
        Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 c2) c2) c2) c2
      have c36 : Nat.Coprime (4 + 32) m :=
        Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 c2) c3) c3
      exact ⟨32 * m, by omega, lift 4 32 m c4 c32 c36 (by decide)⟩
  exact h3 n hn (by omega)

end OMA.R_oeis_a085044_R1
