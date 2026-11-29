import FormalConjectures.ErdosProblems.«1093»

-- Reduction Erdos1093.erdos_1093.parts.i.R1 of Erdős Problem 1093 — i
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Unique-smooth-index pure-ℕ reduction of Erdős Problem 1093 (i)

For `2 * k ≤ n`, every integer `n - i` (`0 ≤ i < k`) is positive (`≥ k + 1 ≥ 1`), so
`n - i ∈ Nat.smoothNumbers (k + 1)` holds iff every prime divisor of `n - i` is at most `k`.
Hence `deficiency n k = 1` is equivalent to `1 ≤ k` together with a unique index `i₀ < k` such
that `n - i₀` is `k`-smooth while every other `i < k` (`i ≠ i₀`) has a prime divisor `p > k` of
`n - i`. Expressing infinitude of the pair set via unbounded `k + n` eliminates `deficiency`,
`Nat.smoothNumbers`, `Set.Infinite`, and `ℕ × ℕ` completely.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_i_R1

/-- Bridge: `deficiency n k = 1` unpacking via singleton filter cardinality and unbounded `k + n`
infinitude reduce `Erdos1093.erdos_1093.parts.i` to pure-`ℕ` prime-divisor arithmetic. -/
def H1 : Prop :=
  (∀ B : ℕ, ∃ k n i₀ : ℕ, B ≤ k + n ∧ 1 ≤ k ∧ 2 * k ≤ n ∧ i₀ < k ∧
    (∀ p : ℕ, p.Prime → p ∣ (n - i₀) → p ≤ k) ∧
    (∀ i : ℕ, i < k → i ≠ i₀ → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n - i)) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p)) →
  {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ Erdos1093.deficiency n k = 1 ∧
    ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p}.Infinite

/-- Open core: for every `B : ℕ`, there exist `k ≥ 1`, `n ≥ 2k` with `k + n ≥ B`, and a unique
index `i₀ < k` such that `n - i₀` is `k`-smooth, every other `n - i` (`i < k, i ≠ i₀`) has a
prime divisor `> k`, and every prime dividing `Nat.choose n k` exceeds `k`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k n i₀ : ℕ, B ≤ k + n ∧ 1 ≤ k ∧ 2 * k ≤ n ∧ i₀ < k ∧
    (∀ p : ℕ, p.Prime → p ∣ (n - i₀) → p ≤ k) ∧
    (∀ i : ℕ, i < k → i ≠ i₀ → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n - i)) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p)

theorem main : H1 → H2 → type_of% @Erdos1093.erdos_1093.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1093_erdos_1093_parts_i_R1
