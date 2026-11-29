import Mathlib

/-!
# OEIS A364789: the leading digit of `(n^n)^n` and Benford's law

Source: https://oeis.org/A364789
Credit: @trnorga

The entry defines `a(n)` as the initial decimal digit of `(n^n)^n` (A002489), with the
convention `a(0) = 1`, from `(0^0)^0 = 1`. Its formula line reads
`a(n) = floor(((n^n)^n)/10^floor(log_10((n^n)^n)))`, i.e. the leading digit of `n^(n*n)`.

Marco Ripa (author of the entry) conjectures that this sequence obeys Benford's law.
Benford's law is stated here in the significand (Berger-Hill) form, which is the standard
reading and is strictly stronger than the law for the leading digit alone: for every
`t` in `[1, 10)`, the proportion of indices `n < N` whose term has decimal significand at
most `t` tends to `log_10 t` as `N` grows.

The values `a(0) .. a(60)` were checked against the b-file of the entry.
-/

namespace OMA.S_oeis_a364789

/-- The term being read: `(n^n)^n`, which equals `n^(n*n)`; for `n = 0` this is `1`. -/
def term (n : ℕ) : ℕ := (n ^ n) ^ n

/-- The decimal significand of a natural number: the unique real in `[1, 10)` obtained by
shifting the decimal point so that exactly one digit is left of it. For `m = 0` this
returns `0` (the number of digits of `0` being `0`). -/
noncomputable def significand (m : ℕ) : ℝ :=
  (m : ℝ) / 10 ^ ((Nat.digits 10 m).length - 1)

/-- Benford's law for this sequence: for every `t` in `[1, 10)` the asymptotic relative
frequency of the terms `significand (term n)` that are at most `t` is `log_10 t`. -/
theorem main :
    ∀ t ∈ Set.Ico (1 : ℝ) 10,
      Filter.Tendsto
        (fun N : ℕ =>
          ((Finset.range N).filter (fun n : ℕ => significand (term n) ≤ t)).card / (N : ℝ))
        Filter.atTop
        (nhds (Real.logb 10 t)) := by
  sorry

end OMA.S_oeis_a364789
