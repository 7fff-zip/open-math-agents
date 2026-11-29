import Mathlib

/-!
# OEIS A327421: first disagreement point in a Kolakoski n-chain

Source: https://oeis.org/A327421
Credit: Sudharsan Rajendiran

In a Kolakoski n-chain (n >= 2) there are n sequences seq(1), ..., seq(n) over the alphabet {1, 2}:
seq(1) starts with 2, seq(2), ..., seq(n) start with 1, the run-lengths of seq(i+1) are the terms of
seq(i) for 1 <= i < n, and the run-lengths of seq(1) are the terms of seq(n). A327421(n) is the
(1-based) position of the first term at which seq(n-1) and seq(n) differ, with a(1) = 0 by convention.
The OEIS entry conjectures: 1) as n -> infinity, seq(n) converges to the Kolakoski sequence A000002
and seq(1) converges to the anti-Kolakoski sequence A049705 (whose n-th term is 3 - A000002(n));
2) a(i)/a(i+1) -> 2/3 as i -> infinity.

Conventions: a sequence over {1, 2} is `ℕ → ℕ`, indexed from 0 (index j is the (j+1)-th term).
`expand c r` is the sequence that starts with letter `c`, alternates between `c` and `3 - c` from run
to run, and whose k-th run has length `r k`; its value at position i is determined by the number of
runs that end at or before i. The relation `seq(i+1) = expand 1 (seq i)` says exactly that seq(i+1)
starts with 1 and has run-lengths seq(i). The value of `expand c r` at position i depends only on
`r` at positions below i, so the chain (and likewise the Kolakoski sequence, the unique `K` with
`K = expand 1 K`) is uniquely determined; we therefore quantify over any family `S` with `S n` a
Kolakoski n-chain (`S n i` is seq(i)) and any `K` satisfying the Kolakoski fixed-point equation.
Convergence of sequences over a finite alphabet is read as pointwise eventual equality.
-/

namespace OMA.S_oeis_a327421

/-- The {1,2}-sequence starting with letter `c`, alternating letters between runs, whose k-th run
has length `r k`: at position `i` the letter is `c` if an even number of runs end at or before `i`,
and `3 - c` otherwise. -/
def expand (c : ℕ) (r : ℕ → ℕ) (i : ℕ) : ℕ :=
  if Even ((Finset.range (i + 1)).filter (fun j => ∑ l ∈ Finset.range (j + 1), r l ≤ i)).card
  then c else 3 - c

/-- `s` is a Kolakoski n-chain: `s i` is seq(i) for `1 ≤ i ≤ n`; seq(1) starts with 2 and has
run-lengths seq(n); seq(i) starts with 1 and has run-lengths seq(i-1) for `2 ≤ i ≤ n`. -/
def IsChain (n : ℕ) (s : ℕ → ℕ → ℕ) : Prop :=
  s 1 = expand 2 (s n) ∧ ∀ i, 2 ≤ i → i ≤ n → s i = expand 1 (s (i - 1))

/-- A327421(n) for the family of chains `S`: `0` for `n < 2`, otherwise the 1-based position of
the first term where seq(n-1) and seq(n) of the n-chain `S n` differ. -/
noncomputable def a (S : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 2 then 0 else sInf {j | S n (n - 1) j ≠ S n n j} + 1

theorem main :
    ∀ S : ℕ → ℕ → ℕ → ℕ, (∀ n, 2 ≤ n → IsChain n (S n)) →
      ∀ K : ℕ → ℕ, K = expand 1 K →
        (∀ j, ∀ᶠ n in Filter.atTop, S n n j = K j ∧ S n 1 j = 3 - K j) ∧
          Filter.Tendsto (fun i => (a S i : ℝ) / a S (i + 1)) Filter.atTop (nhds (2 / 3)) := by
  sorry

end OMA.S_oeis_a327421
