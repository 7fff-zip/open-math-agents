import Mathlib

/-!
# OEIS A261580: primes p whose Pell entry point is odd

Source: https://oeis.org/A261580
Credit: Sudharsan Rajendiran

A261580 lists the primes `p` such that A214028(p) is odd, where A214028(n) is the entry point of
`n` in the Pell sequence A000129: the smallest `k ≥ 1` with `n ∣ P(k)`. Jianing Song conjectured
(2019, comment rewritten 2024) that this sequence has density `7/24` in the primes. We state:
`#{p ≤ x : p prime, A214028(p) odd} / π(x) → 7/24` as `x → ∞`.

Conventions: the Pell numbers are `P(0) = 0`, `P(1) = 1`, `P(n+2) = 2 P(n+1) + P(n)`; the entry
point is `sInf {k | 0 < k ∧ p ∣ P(k)}` (this set is nonempty for every `p ≥ 1`); `π` is
`Nat.primeCounting` and the limit is `Filter.Tendsto` along `Filter.atTop` in `ℝ`.
-/

namespace OMA.S_oeis_a261580

/-- The Pell numbers A000129. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- A214028(n): the smallest `k ≥ 1` such that `n` divides the Pell number `P(k)`. -/
noncomputable def entryPoint (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ n ∣ pell k}

theorem main :
    Filter.Tendsto
      (fun x : ℕ => ({p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (entryPoint p)}.ncard : ℝ) /
        (Nat.primeCounting x : ℝ))
      Filter.atTop (nhds (7 / 24)) := by
  sorry

end OMA.S_oeis_a261580
