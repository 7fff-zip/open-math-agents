import Mathlib

/-!
# OEIS A335435: least degree of a polynomial interpolating (i, prime(i)) for i from k to n

Source: https://oeis.org/A335435
Credit: Sudharsan Rajendiran

`T(n,k)` (`1 ≤ k ≤ n`) is the least degree of a polynomial interpolating the points
`(i, prime(i))` for `i` from `k` to `n`. Robert Israel remarks (Jul 2020) that the prime
k-tuples conjecture implies that, for each `k ≥ 2`, each `j` from 1 to `k-1` occurs infinitely
often as `T(n,n-k)`. We state this implication: for every `k ≥ 2` and `1 ≤ j ≤ k - 1` there are
infinitely many `n > k` with `T(n,n-k) = j`.

We take the prime k-tuples conjecture in its quantitative Hardy-Littlewood form (for each nonempty
admissible set of shifts `h`, the count of `n ≤ x` with all `n + d` prime is asymptotic to
`S(h) x / (log x)^|h|`, `S(h)` the singular series); this form is what yields admissible patterns
occurring as runs of consecutive primes, which the claim needs. The hypothesis is defined inline as
`PrimeTuplesConjecture`.

Conventions: polynomials are over `ℚ`; `T n m` is the least `d` such that some polynomial of
`natDegree ≤ d` takes the value `prime(i)` at every `i ∈ [m, n]` (one always exists, by
Lagrange interpolation).
-/

namespace OMA.S_oeis_a335435

/-- A finite set `h` of shifts is admissible if for every prime `p` some residue class avoids
`-h` modulo `p`, i.e. some `r` has `p` dividing no `r + d` with `d ∈ h`. -/
def Admissible (h : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ d ∈ h, ¬ p ∣ r + d

/-- The number of residue classes modulo `p` occupied by `h`. -/
def nu (p : ℕ) (h : Finset ℕ) : ℕ := (h.image (· % p)).card

/-- The Hardy-Littlewood singular series of `h`. -/
noncomputable def singSeries (h : Finset ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (nu (p : ℕ) h : ℝ) / ((p : ℕ) : ℝ)) / (1 - 1 / ((p : ℕ) : ℝ)) ^ h.card

/-- The number of `n ≤ x` such that `n + d` is prime for every `d ∈ h`. -/
def count (h : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun n => ∀ d ∈ h, (n + d).Prime)).card

/-- The prime k-tuples conjecture (Hardy-Littlewood): for every nonempty admissible `h`, the
number of `n ≤ x` with all `n + d` (`d ∈ h`) prime is asymptotic to
`singSeries h * x / (log x)^(card h)`. -/
def PrimeTuplesConjecture : Prop :=
  ∀ h : Finset ℕ, h.Nonempty → Admissible h →
    Asymptotics.IsEquivalent Filter.atTop (fun x : ℕ => (count h x : ℝ))
      (fun x : ℕ => singSeries h * (x : ℝ) / Real.log (x : ℝ) ^ h.card)

/-- `prime(i)`, the `i`-th prime (`prime(1) = 2`). -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- `T(n,m)`: the least degree of a polynomial interpolating `(i, prime(i))` for `i` from `m`
to `n`. -/
noncomputable def T (n m : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
    ∀ i ∈ Finset.Icc m n, P.eval (i : ℚ) = (prime i : ℚ)}

theorem main :
    PrimeTuplesConjecture →
      ∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        Set.Infinite {n : ℕ | k < n ∧ T n (n - k) = j} := by
  sorry

end OMA.S_oeis_a335435
