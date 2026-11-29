import Mathlib

/-!
# OEIS A333779: building the set of primes by m - n and m + n

Source: https://oeis.org/A333779
Credit: @max-otc

Claim: every prime is eventually constructed, i.e. for every prime p there is n with a(n) > 0 and p = a(n) - n or p = a(n) + n.
Conventions: offset 0. a(n) is the least positive m such that m - n and m + n are both prime and neither was produced by an earlier index. It is 0 if no such m exists. For n = 0 the single prime m is produced. Indices with a(n) = 0 add no primes.
Not stated here: Sigrist's remark that Polignac's conjecture would imply all terms are well defined.
-/

namespace OMA.S_oeis_a333779

/-- Least positive m with m - n and m + n prime and both not in S (0 if none). -/
noncomputable def step (S : Finset ℕ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (m - n).Prime ∧ (m + n).Prime ∧ m - n ∉ S ∧ m + n ∉ S}

/-- The set of primes produced by indices below n. -/
noncomputable def used : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => if step (used n) n = 0 then used n
      else used n ∪ {step (used n) n - n, step (used n) n + n}

/-- The sequence a(n). -/
noncomputable def a (n : ℕ) : ℕ := step (used n) n

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 0 < a n ∧ (p = a n - n ∨ p = a n + n) := by
  sorry

end OMA.S_oeis_a333779
