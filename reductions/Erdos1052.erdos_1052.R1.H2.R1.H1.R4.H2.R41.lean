import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2
-- Credit: @Hankyone

/-!
# Erdős 1052, bounded odd part: divisible by 3, or Frei's family with a located bottom prime

The step asks for a bound on the odd part `n / 2 ^ a` over the unitary perfect numbers `n` whose
odd part is not squarefree and whose set `S` of repeated odd primes is not admissible (`a` is the
exponent of `2`). Recall `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing `n`.

All five known unitary perfect numbers are divisible by `3`. The numbers prime to `3` were studied
by Frei (1978), and the smallest odd prime factor by Graham (1989).

* `H1` (a lemma in the direction of Frei's theorem): if `3 ∤ n` then `a` is even, `a ≥ 50`, and
  every odd prime power exactly dividing `n` is `≡ 1 (mod 3)`. Reasons: `3` divides
  `2 ^ a + 1 ∣ n` for odd `a`; `3` divides `1 + q` when `q ≡ 2 (mod 3)`; and the product of
  `1 + 1 / q` over at most `a + 1` distinct `q ≡ 1 (mod 6)` is too small unless `a ≥ 50`.
* `H2` (a lemma, the terminal primes of Graham's analysis): if the smallest odd prime factor `p`
  of `n` divides `n` exactly once, then `p + 1` is a power of `2`. Indeed `p + 1` divides `2 n`,
  and an odd prime `r` dividing `p + 1` would be a prime factor of `n` smaller than `p`.
* `H3` (the remaining core): the odd part is bounded over the `n` of the step that are divisible
  by `3`, or
  that lie in Frei's family (`a ≥ 50` even, all odd prime powers `≡ 1 (mod 3)`) and whose
  smallest odd prime factor is repeated or is a Mersenne prime `2 ^ c - 1` with `c` odd.

The gain over the step: the numbers prime to `3` are put in a rigid form. No prime `≡ 2 (mod 3)`
divides them to an odd power, `2 ^ 50` divides them, and their bottom prime is located: it is
`7`, `31`, `127`, ... (a Mersenne prime with odd exponent, since it must be `≡ 1 (mod 3)`) or it
is a repeated prime. `main` combines the two lemmas: in Frei's family `p ≡ 1 (mod 3)` and
`p + 1 = 2 ^ c` force `c` odd. The core follows from the step, so nothing false is asked.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R41

/-- A unitary perfect number prime to `3` has even exponent `a ≥ 50` of `2`, and all its odd
prime powers are `≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1

/-- The smallest odd prime factor of a unitary perfect number, when it divides it exactly once,
is a Mersenne prime. -/
def H2 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c

/-- Core: the odd part is bounded when `3 ∣ n`, or when `n` is in Frei's family and its smallest
odd prime factor is repeated or equals `2 ^ c - 1` with `c` odd. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (3 ∣ n ∨ (Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
        n.factorization p = 1 → ∃ c : ℕ, Odd c ∧ p + 1 = 2 ^ c)) →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4.H2 := by
  rintro h1 h2 ⟨M, hM⟩
  refine ⟨M, fun n hn hsq S hS hadm => hM n hn hsq S hS hadm ?_⟩
  by_cases hd : 3 ∣ n
  · exact Or.inl hd
  · obtain ⟨he, h50, hmod⟩ := h1 n hn hd
    refine Or.inr ⟨he, h50, hmod, ?_⟩
    intro p hp hp2 hmin hfac
    obtain ⟨c, hc⟩ := h2 n p hn hp hp2 hmin hfac
    refine ⟨c, ?_, hc⟩
    have hp3 : p % 3 = 1 := by
      have h := hmod p hp hp2
      rwa [hfac, pow_one] at h
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨d, rfl⟩ := hodd
    have h4 : 2 ^ (d + d) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R41

