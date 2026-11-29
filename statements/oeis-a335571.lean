import Mathlib

/-!
# OEIS A335571: numbers k such that prime(k+1)^prime(k+3) == prime(k) mod prime(k+2)

Source: https://oeis.org/A335571
Credit: Sudharsan Rajendiran

A335571 lists the `k ≥ 1` with `prime(k+1)^prime(k+3) ≡ prime(k) (mod prime(k+2))`. J. M. Bergot and
Robert Israel remark (Jan 2021) that the prime k-tuples conjecture implies that there are infinitely
many `k` for which `prime(k)` to `prime(k+3)` are of the form `p-32, p-2, p, p+4`, and then
`(p-2)^(p+4) ≡ (-2)^5 ≡ p-32 (mod p)`. We state this implication: under the conjecture there are
infinitely many `k ≥ 1` such that `prime(k), ..., prime(k+3)` are `p-32, p-2, p, p+4` for some
`p` and `k` is in the sequence.

We take the prime k-tuples conjecture in its quantitative Hardy-Littlewood form (for each nonempty
admissible set of shifts `h`, the count of `n ≤ x` with all `n + d` prime is asymptotic to
`S(h) x / (log x)^|h|`, `S(h)` the singular series); this form is what yields admissible patterns
occurring as runs of consecutive primes, which the claim needs. The hypothesis is defined inline as
`PrimeTuplesConjecture`.

Conventions: `prime(i) = Nat.nth Nat.Prime (i - 1)`, so `prime(1) = 2`; the congruence is stated with
`%`.
-/

namespace OMA.S_oeis_a335571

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

theorem main :
    PrimeTuplesConjecture →
      Set.Infinite {k : ℕ | 1 ≤ k ∧
        (∃ p : ℕ, prime k + 32 = p ∧ prime (k + 1) + 2 = p ∧ prime (k + 2) = p ∧
          prime (k + 3) = p + 4) ∧
        prime (k + 1) ^ prime (k + 3) % prime (k + 2) = prime k % prime (k + 2)} := by
  sorry

end OMA.S_oeis_a335571
