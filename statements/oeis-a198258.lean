import Mathlib

namespace OMA.S_oeis_a198258

/-!
# OEIS A198258

Row sums of A197655: number of meanders of length `6 * (n + 1)` composed of arcs of equal
length and central angle 60 degrees (`m = 6`).

Source: https://oeis.org/A198258

Definition of a meander (from OEIS A198258 Comments):
A binary curve `C` is a triple `(m, S, dir)` with `m = 6` such that:
(a) `S` is a list of length `6 * (n + 1)` with values in `{L, R}` starting with `L`
    (encoded as `true = L`, `false = R`),
(b) `dir` is a list of 6 different values (`ZMod 6`), each entry of `S` being allocated a value
    of `dir` starting at `0`,
(c) consecutive `L`s increment the index of `dir` (mod 6),
(d) consecutive `R`s decrement the index of `dir` (mod 6), while `L-R` and `R-L` transitions
    keep `dir` unchanged,
(e) 6 divides the length of `S`, and
(f) `C` is a meander if each value of `dir` in `ZMod 6` occurs `length(S) / 6 = n + 1` times.

OEIS Comment (Susanne Wienand, Oct 29 2011):
  "The terms are proved by brute force for 0 <= n <= 5, but not yet in general."

OEIS Formula (Peter Luschny, Nov 24 2011):
  `a(n) = Sum_{k=0..n} h(n, k) * binomial(n, k)^6`, where
  `h(n, k) = (1 + k) * (1 - ((n - k) / (1 + k))^6) / (1 + 2 * k - n)` if `1 + 2 * k - n ≠ 0`
  else `h(n, k) = 6`.
-/

/-- Direction sequence `dirAt S i : ZMod 6` allocated to a word `S : Fin (6 * (n + 1)) → Bool`
(`true = L`, `false = R`), starting at `0`, incrementing on consecutive `L`s (`true, true`),
decrementing on consecutive `R`s (`false, false`), and unchanged on `L-R` or `R-L`. -/
def dirAt {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) : ℕ → ZMod 6
  | 0 => 0
  | i + 1 =>
    if h : i + 1 < 6 * (n + 1) then
      let prev := S ⟨i, by omega⟩
      let curr := S ⟨i + 1, h⟩
      if prev = true ∧ curr = true then dirAt S i + 1
      else if prev = false ∧ curr = false then dirAt S i - 1
      else dirAt S i
    else dirAt S i

/-- Membership predicate for meanders of length `6 * (n + 1)` with `m = 6`:
starts with `L` (`true`) and visits each direction in `ZMod 6` exactly `n + 1` times. -/
def IsMeander (n : ℕ) (S : Fin (6 * (n + 1)) → Bool) : Prop :=
  S ⟨0, by omega⟩ = true ∧
    ∀ d : ZMod 6, (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => dirAt S i.1 = d)).card = n + 1

instance (n : ℕ) (S : Fin (6 * (n + 1)) → Bool) : Decidable (IsMeander n S) := by
  unfold IsMeander; infer_instance

/-- OEIS A198258: number of meanders of length `6 * (n + 1)` (`n >= 0`). -/
def a198258 (n : ℕ) : ℕ :=
  (Finset.univ.filter (IsMeander n)).card

/-- Peter Luschny's weight `h(n, k)` in OEIS A198258. -/
def h (n k : ℕ) : ℚ :=
  if (1 + 2 * (k : ℤ) - (n : ℤ)) ≠ 0 then
    ((1 + (k : ℚ)) * (1 - (((n : ℚ) - (k : ℚ)) / (1 + (k : ℚ))) ^ 6)) /
      (1 + 2 * (k : ℚ) - (n : ℚ))
  else
    6

/-- Exact closed form for OEIS A198258 for all `n >= 0`:
`a(n) = Sum_{k=0..n} h(n, k) * binomial(n, k)^6`. -/
theorem main :
    ∀ n : ℕ, (a198258 n : ℚ) = ∑ k ∈ Finset.range (n + 1), h n k * ((Nat.choose n k : ℚ) ^ 6) := by
  sorry

end OMA.S_oeis_a198258
