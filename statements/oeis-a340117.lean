import Mathlib

/-!
# A340117: a(n) is the least prime p such that the 2-adic valuation of p+q is n, where q is the next prime after p, or 0 if there is no such p.

Source: https://oeis.org/A340117
Credit: @luciusacarr

The entry (data 2, 7, 5, 3, 53, 139, ..., offset 0) records the claim: Dickson's conjecture
implies that a(n) always exists, as for any n there will be k such that p = 2^(n-1)-1+k*2^n and
q = p+2 = 2^(n-1)+1+k*2^n are primes.

Reading of the source:
* nextPrime(p) is the least prime q > p; a(n) is the least prime p with v_2(p + nextPrime(p)) = n
  (`padicValNat 2`), written with `sInf`, which is 0 when there is no such prime, as in the
  name.
* Dickson's conjecture (hypothesis `Dickson`): for finitely many linear forms a_i*k + b_i with
  integers a_i >= 1 and b_i, if no prime divides the product of the forms for every k >= 0, then
  there are infinitely many k >= 0 for which all forms are positive primes.
* The claim: Dickson's conjecture implies a(n) /= 0 (a(n) exists) for every n >= 0.
-/

namespace OMA.S_oeis_a340117

/-- Dickson's conjecture: if finitely many linear forms `a_i k + b_i` (with `a_i ≥ 1`) have no
prime `ℓ` dividing their product for every `k`, then for infinitely many `k` all of them are
(positive) primes. -/
def Dickson : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℕ) (b : Fin m → ℤ), (∀ i, 0 < a i) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ k : ℕ, ¬ ((ℓ : ℤ) ∣ ∏ i, ((a i : ℤ) * k + b i))) →
    Set.Infinite {k : ℕ | ∀ i, 0 < (a i : ℤ) * k + b i ∧ ((a i : ℤ) * k + b i).natAbs.Prime}

/-- The next prime after `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | p < q ∧ q.Prime}

/-- `a n`: the least prime `p` with `v_2(p + q) = n`, `q` the next prime after `p`; 0 if none. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p | p.Prime ∧ padicValNat 2 (p + nextPrime p) = n}

theorem main : Dickson → ∀ n : ℕ, a n ≠ 0 := by
  sorry

end OMA.S_oeis_a340117
