import FormalConjectures.ErdosProblems.«409»

-- Reduction Erdos409.erdos_409.parts.ii.R1 of Erdős Problem 409 — ii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# König-chain preimage-orbit reduction of Erdős Problem 409 (ii)

Because `φ(m) → ∞` as `m → ∞`, every integer has only finitely many direct preimages under
`f(m) = φ(m) + 1`, so the preimage tree `{n | ∃ i, f^[i] n = p}` is locally finite. By König's
Lemma, this tree is infinite if and only if there is an infinite backward preimage chain
`a : ℕ → ℕ` with `a 0` prime, `a 0 < a 1`, and `φ(a (k + 1)) + 1 = a k` for all `k`.

In `H1`, we prove by induction (using `Nat.totient_lt` and `Nat.totient_eq_iff_prime`) that any
such chain is automatically strictly increasing (`StrictMono a`, with every `a (k + 1)` composite)
and satisfies `(φ · + 1)^[k] (a k) = a 0`, eliminating `Function.iterate`, `∃ i`, and
`Set.Infinite` losslessly.
-/

namespace OMA.R_Erdos409_erdos_409_parts_ii_R1

open scoped Nat

/-- Bridge: induction via `Nat.totient_lt` and `Nat.totient_eq_iff_prime` shows any backward
preimage chain `a 0 < a 1` with `φ (a (k + 1)) + 1 = a k` is strictly increasing and lies in the
preimage tree of the prime `a 0`, eliminating `Function.iterate` and `Set.Infinite`. -/
def H1 : Prop :=
  (∃ a : ℕ → ℕ, (a 0).Prime ∧ a 0 < a 1 ∧ ∀ k : ℕ, φ (a (k + 1)) + 1 = a k) →
  ∃ (p : ℕ) (_ : p.Prime), {n : ℕ | ∃ i : ℕ, (φ · + 1)^[i] n = p}.Infinite

/-- Open core: there exists an infinite backward preimage chain `a : ℕ → ℕ` rooted at a prime
`a 0` with `a 0 < a 1` and `φ (a (k + 1)) + 1 = a k` for all `k : ℕ`. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ, (a 0).Prime ∧ a 0 < a 1 ∧ ∀ k : ℕ, φ (a (k + 1)) + 1 = a k

theorem main : H1 → H2 → type_of% @Erdos409.erdos_409.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos409_erdos_409_parts_ii_R1
