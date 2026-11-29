import Mathlib

/-!
# A lower bound for a quadratic floor sum

Source: https://mathoverflow.net/questions/515251
Credit: @jarrettbranch

Let `p` be a prime with `p ≡ 3 (mod 4)` and `F(p) = Σ_{a=1}^{(p-1)/2} ⌊a^2/p⌋`. The question asks how
to prove that *`F(p) > (p-1)(p-5)/24`* (known via the class number formula; an elementary proof is
wanted).

Conventions:
* `⌊a^2/p⌋` is natural-number division. The inequality is stated after multiplying by `24`, in `ℤ`.
* `main` states the inequality.
-/

namespace OMA.S_mo_515251

/-- The floor sum `F(p)`. -/
def F (p : ℕ) : ℕ := ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 / p

/-- The inequality of mo-515251. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ((p : ℤ) - 1) * ((p : ℤ) - 5) < 24 * (F p : ℤ) := by
  sorry

end OMA.S_mo_515251
