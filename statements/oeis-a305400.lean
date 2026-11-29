import Mathlib

/-!
# OEIS A305400: liminf of A073918(n)/A002110(n) equals 1

Source: https://oeis.org/A305400

Credit: @max-otc

Claim: the conjecture that lim inf A073918(n)/A002110(n) = 1, where A073918(n) is the least prime p
with omega(p-1) = n and A002110(n) is the product of the first n primes.
Conventions: n starts at 0 (OEIS offset), the ratio is taken in ℝ, and omega(p-1) is the card of primeFactors.
Not stated here: the lim sup (stated as unknown) and the reformulation a(n) = round(x).
-/

namespace OMA.S_oeis_a305400

/-- A002110: product of the first n primes. -/
noncomputable def primorialSeq (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A073918: least prime p with omega(p-1) = n. -/
noncomputable def A073918 (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (p - 1).primeFactors.card = n}

theorem main :
    Filter.liminf (fun n : ℕ => (A073918 n : ℝ) / (primorialSeq n : ℝ)) Filter.atTop = 1 := by
  sorry

end OMA.S_oeis_a305400
