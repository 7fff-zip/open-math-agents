import Mathlib

/-!
# Determinants det[(i ± j)((i ± j)/p)]

Source: https://mathoverflow.net/questions/326890
Credit: @jarrettbranch

For an odd prime `p`, let `D_p^± = det[(i ± j)((i ± j)/p)]_{1 ≤ i,j ≤ (p-1)/2}` (Legendre symbol). The
question states the conjecture (Z.-W. Sun): *Let p > 5 be a prime. If p ≡ 1 (mod 4), then
(D_p^+ / p) = 1 = (D_p^- / p). If p ≡ 3 (mod 4), then p ∤ D_p^+ D_p^-.* (A further refinement for
`p ≡ 7 (mod 8)` involving the class number `h(-p)` is not formalized.)

Conventions:
* The matrices are indexed by `Fin ((p-1)/2)`, with `i, j` standing for `i + 1, j + 1`; the
  determinants are computed in `ℤ`.
* `main` states the two parts quoted above, as a conjunction.
-/

namespace OMA.S_mo_326890

/-- `D_p^+` (`s = 1`) and `D_p^-` (`s = -1`). -/
noncomputable def D (p : ℕ) [Fact p.Prime] (s : ℤ) : ℤ :=
  (Matrix.of fun i j : Fin ((p - 1) / 2) =>
    ((i : ℤ) + 1 + s * ((j : ℤ) + 1)) * legendreSym p ((i : ℤ) + 1 + s * ((j : ℤ) + 1))).det

/-- The conjecture of mo-326890 (first two parts). -/
theorem main : ∀ p : ℕ, (hp : p.Prime) → 5 < p →
    haveI := Fact.mk hp
    (p % 4 = 1 → legendreSym p (D p 1) = 1 ∧ legendreSym p (D p (-1)) = 1) ∧
    (p % 4 = 3 → ¬ (p : ℤ) ∣ D p 1 * D p (-1)) := by
  sorry

end OMA.S_mo_326890
