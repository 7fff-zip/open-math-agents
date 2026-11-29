import Mathlib

/-!
# A319480 conjecture: parity of N(p)

Source: https://oeis.org/A319480
Credit: @max-otc

Claim: for every odd prime p, let N(p) be the number of pairs (i,j) with 0 < i < j < p/2 and R(i^2,p) > R(j^2,p). Then N(p) ≡ floor((p+1)/8) (mod 2).
Conventions: R(k,p) is the r in 0..(p-1)/2 with k ≡ ±r mod p, computed as min (k mod p) (p - k mod p) for natural k.
The condition j < p/2 is written 2*j < p.
-/

namespace OMA.S_oeis_a319480

/-- R(k,p): the unique r in 0..(p-1)/2 with k ≡ r or -r (mod p). -/
def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

/-- Number of pairs (i,j) with 0 < i < j < p/2 and R(i^2,p) > R(j^2,p). -/
def N (p : ℕ) : ℕ :=
  ((Finset.Ioo 0 p ×ˢ Finset.Ioo 0 p).filter
    (fun x => x.1 < x.2 ∧ 2 * x.2 < p ∧ R (x.2 ^ 2) p < R (x.1 ^ 2) p)).card

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → N p % 2 = ((p + 1) / 8) % 2 := by
  sorry

end OMA.S_oeis_a319480
