import Mathlib

/-!
# A389110: Clopper-Pearson worst-case width, bound by 4n^2+n-1

Source: https://oeis.org/A389110

Credit: @max-otc

Claim: a(n) <= 4n^2+n-1 for 1 <= n <= 48, with equality exactly at n = 2..5 (equality stated for n = 2..5), and a(n) < 4n^2+n-1 for all n >= 6.
Conventions: offset 1. The Clopper-Pearson endpoints are defined through binomial tails: L(m,k) is the infimum of p in [0,1] with P(X>=k) >= 0.025, and U(m,k) is the supremum of p in [0,1] with P(X<=k) >= 0.025. This agrees with the inverse incomplete beta definitions, including the k=0 and k=m extremes.
-/

namespace OMA.S_oeis_a389110

/-- Binomial probability P(X = j) for X ~ Bin(m,p). -/
noncomputable def pmf (m j : ℕ) (p : ℝ) : ℝ := (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

/-- Lower Clopper-Pearson endpoint L(m,k). -/
noncomputable def L (m k : ℕ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ (0.025:ℝ) ≤ ∑ j ∈ Finset.Icc k m, pmf m j p}

/-- Upper Clopper-Pearson endpoint U(m,k). -/
noncomputable def U (m k : ℕ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ (0.025:ℝ) ≤ ∑ j ∈ Finset.range (k + 1), pmf m j p}

/-- Worst-case width W(m) = max over k in 0..m of U(m,k) - L(m,k). -/
noncomputable def W (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, by simp⟩ (fun k => U m k - L m k)

/-- a(n) = least m >= 1 with W(m) <= 1/n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ W m ≤ 1 / (n : ℝ)}

theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≤ 48 → a n ≤ 4 * n ^ 2 + n - 1) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 5 → a n = 4 * n ^ 2 + n - 1) ∧
    (∀ n : ℕ, 6 ≤ n → a n < 4 * n ^ 2 + n - 1) := by
  sorry

end OMA.S_oeis_a389110
