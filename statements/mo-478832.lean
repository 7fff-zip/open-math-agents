import Mathlib

/-!
# On A088352 as an antidiagonal sums of A129179

Source: https://mathoverflow.net/questions/478832
Credit: @xor2k

Posing sentences (user231922, 2024-09-14), quoted:

  Let a(n) be A088352. Here a(n) is an integer sequence with generating function A(x) such that
  A(x) = 1/(1-x-x^2/(1-x^3-x^4/(1-x^5-x^6/(1-x^7-x^8/...)))).
  Let T(n, k) be A129179 (i.e., T(n, k) is the number of Schroeder paths of semilength n such
  that the area between the x-axis and the path is k (n >= 0, 0 <= k <= n^2)).
  I conjecture that sum_{k >= 0} T(n-k, k) = a(n). [...] Is there a way to prove it?

Reading choices:

* `T` is the combinatorial definition quoted above (the OEIS A129179 definition): a Schroeder
  path of semilength `n` is a lattice path from `(0,0)` to `(2n,0)` with steps `U = (1,1)`,
  `D = (1,-1)`, `F = (2,0)` never going below the x-axis. The recurrence for the row
  polynomials `R(n,q)` that the post also mentions is not used as the definition (on OEIS it
  is itself a conjecture of M. Kurkov).
* A path is a list of steps, read from left to right, starting at height `0`. `ok h p` says
  that `p`, started at height `h`, never goes below `0` and ends at height `0`. `len2 p` is
  the horizontal length of `p` (so semilength `n` means `len2 p = 2 * n`), and `area2 h p` is
  twice the area between the x-axis and `p` started at height `h` (a `U` step from height
  `h` has area `h + 1/2`, a `D` step from height `h` has area `h - 1/2`, an `F` step at height
  `h` has area `2h`). Area `k` means `area2 0 p = 2 * k`.
* The sum over `k >= 0` is the finite sum over `k = 0, ..., n` (for `k > n` the index `n - k`
  is negative).
* No infinite continued fraction is used. `cf N j` is the continued fraction truncated at
  depth `N`, starting at level `j`, with tail `1`:
  `cf 0 j = 1`, `cf (N+1) j = 1 / (1 - x^(2j+1) - x^(2j+2) * cf N (j+1))`, as formal power
  series over the rationals, so `A(x)` is the limit of `cf N 0`. This is exactly the
  truncation used by the PARI/GP check in the post (depth `n` for `a(n)`). Replacing the tail
  at depth `N` changes only coefficients of degree at least `2 + 4 + ... + 2N = N(N+1)`, so
  for every `N >= n` the coefficient of `x^n` in `cf N 0` is `a(n)`. The claim is stated for
  every `N >= n`, and so also contains this stabilisation.

Numeric check (python, same definitions): rows 0..4 of `T` agree with the A129179 DATA, the
sums for `n = 0..8` are `1, 1, 2, 3, 5, 9, 16, 28, 50`, and the coefficients of `cf N 0` for
`N >= 4`, degree < 20, agree with the A088352 DATA (1, 1, 2, 3, 5, 9, 16, 28, 50, 89, ...).

The question has no answers on the page.
-/

namespace OMA.S_mo_478832

/-- The steps of a Schroeder path: `U = (1,1)`, `D = (1,-1)`, `F = (2,0)`. -/
inductive Step
  | U
  | D
  | F
  deriving DecidableEq

/-- `ok h p`: the path `p` started at height `h` never goes below the x-axis and ends on it. -/
def ok : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => ok (h + 1) p
  | h, Step.D :: p => 1 ≤ h ∧ ok (h - 1) p
  | h, Step.F :: p => ok h p

/-- The horizontal length of a path. -/
def len2 : List Step → ℕ
  | [] => 0
  | Step.U :: p => len2 p + 1
  | Step.D :: p => len2 p + 1
  | Step.F :: p => len2 p + 2

/-- Twice the area between the x-axis and the path started at height `h`. -/
def area2 : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => (2 * h + 1) + area2 (h + 1) p
  | h, Step.D :: p => (2 * h - 1) + area2 (h - 1) p
  | h, Step.F :: p => 4 * h + area2 h p

/-- A129179: the number of Schroeder paths of semilength `n` with area `k`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {p : List Step | ok 0 p ∧ len2 p = 2 * n ∧ area2 0 p = 2 * k}

open PowerSeries in
/-- The continued fraction of A088352 truncated at depth `N`, from level `j`, with tail `1`. -/
noncomputable def cf : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | N + 1, j => (1 - X ^ (2 * j + 1) - X ^ (2 * j + 2) * cf N (j + 1))⁻¹

/-- For every `n` and every truncation depth `N >= n`: `[x^n] A(x) = sum_k T(n-k, k)`. -/
theorem main : ∀ n N : ℕ, n ≤ N →
    PowerSeries.coeff n (cf N 0) = ∑ k ∈ Finset.range (n + 1), (T (n - k) k : ℚ) := by
  sorry

end OMA.S_mo_478832
