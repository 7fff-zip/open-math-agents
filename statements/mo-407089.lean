import Mathlib

/-!
# Structure of maximal Ramsey colorings

Source: https://mathoverflow.net/questions/407089

Credit: @max-otc

Claim: for n ≥ 2 and every maximal Ramsey(a_1,...,a_n)-coloring of K_M with M = R(a_1,...,a_n) - 1, there are L = R(a_2,...,a_n) - 1 vertices spanning no edge of color 1. The asker expects this to hold (it does for n = 2).
Conventions: colors are Fin n with color 1 being index 0; edges are Sym2 elements and only non-diagonal ones are looked at. We assume every a_i ≥ 2, because for a_1 = 1 we get M = 0 and the claim fails trivially.
Not stated here: the question about a standard name for these colorings.
-/

namespace OMA.S_mo_407089

/-- Multicolor Ramsey number: least N such that every edge coloring of K_N with k colors
has a color i and a set of a i vertices all of whose pairwise edges have color i. -/
noncomputable def ramsey {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : Sym2 (Fin N) → Fin k, ∃ i : Fin k, ∃ S : Finset (Fin N),
    S.card = a i ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = i}

theorem main : ∀ (m : ℕ) (a : Fin (m + 2) → ℕ), (∀ i, 2 ≤ a i) →
    ∀ c : Sym2 (Fin (ramsey a - 1)) → Fin (m + 2),
      (∀ i : Fin (m + 2), ∀ S : Finset (Fin (ramsey a - 1)),
        S.card = a i → ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = i)) →
      ∃ S : Finset (Fin (ramsey a - 1)),
        S.card = ramsey (fun j : Fin (m + 1) => a j.succ) - 1 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) ≠ 0 := by
  sorry

end OMA.S_mo_407089
