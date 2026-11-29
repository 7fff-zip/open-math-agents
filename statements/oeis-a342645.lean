import Mathlib

/-!
# OEIS A342645: diagonals of the stable major-index triangle

Source: https://oeis.org/A342645
Credit: @darylmartis

For permutations on s letters, the major-index generating polynomial is
(∏_{j=1}^s (1-q^j))/(1-q)^s. For s ≥ n we can obtain its q^n coefficient
by replacing the numerator with E_n(q) = ∏_{j=1}^n (1-q^j). Thus the stable polynomial in
s is [q^n] E_n(q) exp(s (-log(1-q))). Taking its s^k coefficient and
multiplying by n! gives n!/k! times [q^(n-k)] of
E_{n-k}(q) (-log(1-q)/q)^k. The finite truncations below preserve this
coefficient. The diagonal exists for every n ≥ m, including n = m.

The leading coefficient in A342645 is |A290030(m)/A053657(m+1)|.
Write M_m = A053657(m+1). Bencherif, “Sur une propriété des polynômes
de Nörlund”, §1.1 and Lemma 1 (1.13), shows that (M_m/m!) B_m^(s)
is the primitive numerator of the Nörlund polynomial and that B_m^(s)
has leading coefficient (-1/2)^m. By the definition of A290030 the
absolute ratio is therefore 1/(2^m m!), including m = 0.
See https://doi.org/10.5802/acirm.36 and https://oeis.org/A290030 .
-/

namespace OMA.S_oeis_a342645

open Polynomial

noncomputable def euler (m : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range m, (1 - X ^ (j + 1))

noncomputable def logTail (m : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (m + 1), C (((i : ℚ) + 2)⁻¹) * X ^ i

noncomputable def triangle (n k : ℕ) : ℚ :=
  if k ≤ n then
    (n.descFactorial (n - k) : ℚ) *
      (euler (n - k) * (1 + X * logTail (n - k)) ^ k).coeff (n - k)
  else 0

theorem main :
    ∀ m : ℕ, ∃ P : ℚ[X], P.natDegree = 2 * m ∧
      P.leadingCoeff = ((2 : ℚ) ^ m * (m.factorial : ℚ))⁻¹ ∧
      ∀ n : ℕ, m ≤ n → P.eval (n : ℚ) = triangle n (n - m) := by
  sorry

end OMA.S_oeis_a342645
