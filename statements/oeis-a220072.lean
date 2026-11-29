import Mathlib

/-!
# OEIS A220072: least prime p modulo which Sum_{k=0..n} A005117(k+1) x^(n-k) is irreducible

Source: https://oeis.org/A220072
Credit: Sudharsan Rajendiran

Let `SF_n(x) = Sum_{k=0..n} A005117(k+1) x^(n-k)`, where A005117 lists the squarefree numbers
`1, 2, 3, 5, 6, 7, ...`. A220072(n) (offset 1) is the least prime `p` such that `SF_n(x)` is
irreducible modulo `p`. Zhi-Wei Sun conjectured that for any `n > 0`, `a(n) ≤ n(n+1)`, and that the
Galois group of `SF_n(x)` over the rationals is isomorphic to the symmetric group `S_n`. We state
both: for every `n > 0` there is a prime `p ≤ n(n+1)` modulo which `SF_n` is irreducible (which is
equivalent to `a(n) ≤ n(n+1)`), and `Gal(SF_n / ℚ) ≃* S_n`.

Conventions: A005117(k+1) is `Nat.nth Squarefree k` (0-indexed). Irreducible modulo `p` means
`Irreducible` of the image of `SF_n` in `(ZMod p)[X]` (its leading coefficient is `1`). The Galois
group is `Polynomial.Gal` of `SF_n` mapped to `ℚ[X]`.
-/

namespace OMA.S_oeis_a220072

open Polynomial

/-- `SF_n(x) = Sum_{k=0..n} A005117(k+1) x^(n-k)` over `ℤ`. -/
noncomputable def sfPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((Nat.nth Squarefree k : ℕ) : ℤ) * X ^ (n - k)

/-- `f` is irreducible modulo `p`. -/
def IrredMod (f : ℤ[X]) (p : ℕ) : Prop :=
  Irreducible (f.map (Int.castRingHom (ZMod p)))

theorem main :
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ p ≤ n * (n + 1) ∧ IrredMod (sfPoly n) p) ∧
    (∀ n : ℕ, 0 < n →
      Nonempty (((sfPoly n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n))) := by
  sorry

end OMA.S_oeis_a220072
