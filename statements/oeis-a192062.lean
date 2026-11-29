import Mathlib

/-!
OEIS A192062: the iterated prime quotient conjecture.
Sources: https://oeis.org/A192062 and https://oeis.org/A191971.
Credit: 7fff-zip with Codex (gpt-6-astra).

The pairs below encode consecutive even and odd rows of the two arrays,
using their defining recurrences, including the column j=0. The first
quotient array is A191971; subsequent arrays divide the value at p*n by
the value at n, successively for p=3,5,7,11,13,17,... . Rational division
does not assume the conjectured integrality. The doubling identity links
this chain to the original array T, also at row zero.

The last two clauses state the triangular-number identities conjectured
in the same entry. Their denominators are cleared, with triangular(k)
written as k*(k+1)/2, so all expressions remain integral.
-/

namespace OMA.S_oeis_a192062

def tPair (j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | m+1 => let (e,o) := tPair j m; (e+o,o+j*(e+o))

def aPair (j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | m+1 => let (e,o) := aPair j m; (e+j*o,e+(j+1)*o)

def T (n j : ℕ) : ℕ :=
  if n%2=0 then (tPair j (n/2)).1 else (tPair j (n/2)).2

def A (n j : ℕ) : ℕ :=
  if n%2=0 then (aPair j (n/2)).1 else (aPair j (n/2)).2

noncomputable def stage : ℕ → ℕ → ℕ → ℚ
  | 0,n,j => A n j
  | r+1,n,j => stage r (Nat.nth Nat.Prime (r+1)*n) j / stage r n j

theorem main :
    (∀ n j, T (2*n) j = A n j * T n j) ∧
    (∀ r n j, ∃ z : ℤ, stage r n j = z) ∧
    (∀ i j, 0 < i →
      j*T (2*i-1) j*(T (2*i) j)^2*T (2*i+1) j =
        (j*(T (2*i) j)^2)*(j*(T (2*i) j)^2+1)) ∧
    (∀ i j,
      j*T (2*i) j*(T (2*i+1) j)^2*T (2*i+2) j =
        (j*T (2*i) j*T (2*i+2) j)*(j*T (2*i) j*T (2*i+2) j+1)) := by
  sorry

end OMA.S_oeis_a192062
