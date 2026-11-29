import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1

/-!
Reduction of step Mathoverflow75792.complexity_two_pow.R1.H2 (`‖2^n‖ ≥ 2n`).

Look at the last operation of an expression of `2^n` with fewer than `2n` ones, by strong induction on `n`.
* Product `2^n = x * y` with `x, y < 2^n`: both factors are smaller powers of two, and induction gives
  at least `2i + 2(n-i)` ones.
* Sum `2^n = x + y` with `x ≤ y`: Selfridge's bound `m^3 ≤ 3^k` (H1) gives `(x*y)^3 ≤ 3^(2n-1)`, and
  `y ≥ 2^(n-1)`, so `8^(n-1) * x^3 ≤ 3^(2n-1)`, i.e. `x ≲ 1.04^n`.
So the only possible counterexamples are `2^n = x + (2^n - x)` with a tiny summand `x` (for `n ≤ 9` only `x = 1`),
which is the open core H2. H2 may use the conjecture for smaller exponents.
-/

-- Reduction Mathoverflow75792.complexity_two_pow.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R1.H2
-- Splits `‖2^n‖ ≥ 2n` into Selfridge's lower bound and the additive case with a tiny summand.

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1

open Mathoverflow75792

/-- Selfridge's bound (known): a number reachable with `k` ones satisfies `m^3 ≤ 3^k`, i.e. `‖m‖ ≥ 3 log₃ m`. -/
def H1 : Prop := ∀ m k : ℕ, Reachable m k → m ^ 3 ≤ 3 ^ k

/-- Open core: a sum `x + y = 2^n` with a tiny summand `x` (`8^(n-1) * x^3 ≤ 3^(2n-1)`) needs at least `2n` ones,
given the conjecture for every smaller exponent. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ i : ℕ, 0 < i → i < n → ∀ k < 2 * i, ¬ Reachable (2 ^ i) k) →
    ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y → 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) →
      Reachable x a → Reachable y b → 2 * n ≤ a + b

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn k hk hr
  have h2le : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨m₁, hm₁, m₂, hm₂, n₁, hn₁, n₂, hn₂, hsum, hr₁, hr₂, hop⟩ :=
    (reachable_iff_of_two_le _ _ h2le).1 hr
  rcases hop with hadd | hmul
  · -- sum: order the summands
    have key : ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y → Reachable x a → Reachable y b → a + b = k → False := by
      intro x y a b hxy hle hx hy hab
      by_cases hsmall : 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1)
      · have := h2 n hn (fun i hi hin k hk => ih i hin hi k hk) x y a b hxy hle hsmall hx hy
        omega
      · apply hsmall
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have hy2 : 2 ^ (n - 1) ≤ y := by omega
        have h8 : 8 ^ (n - 1) = (2 ^ (n - 1)) ^ 3 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        calc 8 ^ (n - 1) * x ^ 3 ≤ y ^ 3 * x ^ 3 := by
              rw [h8]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy2 3)
          _ = x ^ 3 * y ^ 3 := mul_comm _ _
          _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul (h1 _ _ hx) (h1 _ _ hy)
          _ = 3 ^ (a + b) := (pow_add _ _ _).symm
          _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases le_total m₁ m₂ with hle | hle
    · exact key m₁ m₂ n₁ n₂ hadd hle hr₁ hr₂ hsum
    · exact key m₂ m₁ n₂ n₁ (by omega) hle hr₂ hr₁ (by omega)
  · -- product: both factors are smaller powers of two
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
    have hm₂' : m₂ = 2 ^ (n - i) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
      rw [hmul, ← pow_add]
      congr 1
      omega
    subst hm₂'
    have hin : i < n := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hm₁
    have hi0 : 0 < i := by
      by_contra h0
      have : n - i = n := by omega
      rw [this] at hm₂
      exact lt_irrefl _ hm₂
    have a1 : 2 * i ≤ n₁ := by
      by_contra h
      exact ih i hin hi0 n₁ (by omega) hr₁
    have a2 : 2 * (n - i) ≤ n₂ := by
      by_contra h
      exact ih (n - i) (by omega) (by omega) n₂ (by omega) hr₂
    omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1
