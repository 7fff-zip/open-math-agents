import Mathlib

/-!
# OEIS A163183: Primes dividing 2^j + 1 for some odd j

Source: https://oeis.org/A163183
Credit: Sudharsan Rajendiran

A163183 lists the primes `p` such that `p ∣ 2^j + 1` for some odd `j` (equivalently, the
multiplicative order of `-2` modulo `p` is odd). Jianing Song (Jun 22 2025) conjectured that this
sequence has density `7/24` among the primes. We state this as relative natural density:
`#{p ≤ x : p in A163183} / #{p ≤ x : p prime} → 7/24` as `x → ∞`.

Conventions: `x : ℕ`, counts are `Set.ncard` of finite sets of naturals bounded by `x`.
-/

namespace OMA.S_oeis_a163183

/-- Membership in A163183: `p` is a prime dividing `2^j + 1` for some odd `j`. -/
def InSeq (p : ℕ) : Prop := p.Prime ∧ ∃ j : ℕ, Odd j ∧ p ∣ 2 ^ j + 1

/-- The number of terms of A163183 that are at most `x`. -/
noncomputable def count (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ InSeq p}

/-- The number of primes at most `x`. -/
noncomputable def primeCount (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ p.Prime}

theorem main :
    Filter.Tendsto (fun x : ℕ => (count x : ℝ) / (primeCount x : ℝ)) Filter.atTop
      (nhds (7 / 24)) := by
  sorry

end OMA.S_oeis_a163183
