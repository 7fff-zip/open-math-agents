import Mathlib

/-!
# MO 220321: a decomposition strengthening of the Sauer-Shelah lemma

Source: https://mathoverflow.net/questions/220321
Credit: Sudharsan Rajendiran

Let `S ⊆ {-1,1}^n` and for `A ⊆ [n]` let `P_A(S)` be the coordinate projection of `S` onto the
coordinates in `A`. Assume `|P_A(S)| > 2^(c|A|)` for every `A`, for a fixed constant `c > 0`. The
question asks whether `[n]` can then be partitioned into a number `M = M(c)` of sets
`B_1, ..., B_M` (depending only on `c`, not on `n`) with `|P_{B_i}(S)| = 2^|B_i|` for each `i`,
i.e. each `B_i` is shattered by `S`. We state the affirmative answer.

Conventions: `{-1,1}` is encoded as `Bool`. The hypothesis is imposed for every nonempty `A`
(for `A = ∅` the strict inequality `1 > 2^0` can never hold, so the question must mean nonempty
`A`). A partition into `M` sets is a map `g : Fin n → Fin M` with `B_i = g⁻¹(i)`; empty parts are
allowed (they are trivially shattered), so this means at most `M` nonempty parts.
-/

namespace OMA.S_mo_220321

/-- The coordinate projection `P_A(S)` of `S` onto the coordinates in `A`. -/
def proj {n : ℕ} (S : Finset (Fin n → Bool)) (A : Finset (Fin n)) : Finset (A → Bool) :=
  S.image (fun x => fun j : A => x j)

theorem main :
    ∀ c : ℝ, 0 < c → ∃ M : ℕ, ∀ n : ℕ, ∀ S : Finset (Fin n → Bool),
      (∀ A : Finset (Fin n), A.Nonempty → (2 : ℝ) ^ (c * A.card) < (proj S A).card) →
      ∃ g : Fin n → Fin M, ∀ i : Fin M,
        (proj S (Finset.univ.filter (fun j => g j = i))).card =
          2 ^ (Finset.univ.filter (fun j => g j = i)).card := by
  sorry

end OMA.S_mo_220321
