import Mathlib

/-!
# A277602: indices n with A092488(n) < A068527(n)

Source: https://oeis.org/A277602

Credit: @max-otc

Claim (David A. Corneth, Oct 26 2016): A092488(n) ≤ A068527(n) for all n ≥ 1, and for k ≥ 1, 1 ≤ m with m + 1 < 2k + 1, if k^2 + m is not in the sequence then k^2 + m + 1 is not either (so the m with k^2 + m in the sequence form an initial segment 1..t, t < 2k + 1).
Conventions: A092488 has offset 1, A068527 is evaluated at n ≥ 1, and the sequence is the set of n ≥ 1 with A092488(n) < A068527(n).
Not stated here: the vague phrase 'm is fairly small compared to k^2'.
-/

namespace OMA.S_oeis_a277602

/-- A092488(n): least k such that some nonempty subset of {n, ..., n+k} has product a square. -/
noncomputable def A092488 (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc n (n + k) ∧ S.Nonempty ∧ IsSquare (∏ i ∈ S, i)}

/-- A068527(n): difference between the smallest square ≥ n and n. -/
noncomputable def A068527 (n : ℕ) : ℕ :=
  sInf {m : ℕ | IsSquare (n + m)}

/-- Membership in A277602: n ≥ 1 and A092488(n) < A068527(n). -/
def InSeq (n : ℕ) : Prop := 1 ≤ n ∧ A092488 n < A068527 n

theorem main :
    (∀ n : ℕ, 1 ≤ n → A092488 n ≤ A068527 n) ∧
    (∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m + 1 < 2 * k + 1 →
      ¬ InSeq (k ^ 2 + m) → ¬ InSeq (k ^ 2 + m + 1)) := by
  sorry

end OMA.S_oeis_a277602
