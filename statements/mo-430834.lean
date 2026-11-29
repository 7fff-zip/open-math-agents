import Mathlib

/-!
# Hamiltonian paths in {0,1}^n with rotations and a bit flip at position 0

Source: https://mathoverflow.net/questions/430834
Credit: Sudharsan Rajendiran

On `{0,1}^n` let `ℓ_n` be the left rotation `(ℓ_n x)_k = x_{k+1}` (indices mod `n`), `r_n` its inverse,
and `b_n` the flip of the bit at position `0`. Let `E_n` join `x ≠ y` whenever `y` is `ℓ_n x`, `r_n x`
or `b_n x`. The question asks whether this graph has a Hamiltonian path for every `n > 1` (or even a
Hamiltonian cycle). A comment shows there is no Hamiltonian cycle (`0^n` and `1^n` have degree one),
and another reports that computations find a Hamiltonian path for all `n ≤ 6`. We state the
affirmative answer for Hamiltonian paths.

Conventions: vectors are `Fin n → Bool`; `ℓ_n x = x ∘ finRotate n`; the graph is
`SimpleGraph.fromRel`, which symmetrizes the relation and removes loops; a Hamiltonian path is a walk
`p` with `p.IsHamiltonian` (every vertex visited exactly once).
-/

namespace OMA.S_mo_430834

/-- Left rotation `(ℓ x)_k = x_{k+1 mod n}`. -/
def rotL (n : ℕ) (x : Fin n → Bool) : Fin n → Bool := x ∘ finRotate n

/-- Right rotation, the inverse of the left rotation. -/
def rotR (n : ℕ) (x : Fin n → Bool) : Fin n → Bool := x ∘ (finRotate n).symm

/-- Flip of the bit at position `0`. -/
def flip0 (n : ℕ) (x : Fin n → Bool) : Fin n → Bool := fun k => if k.val = 0 then !x k else x k

/-- The graph `({0,1}^n, E_n)`. -/
def G (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel fun x y => y = rotL n x ∨ y = rotR n x ∨ y = flip0 n x

theorem main :
    ∀ n : ℕ, 1 < n → ∃ (a b : Fin n → Bool) (p : (G n).Walk a b), p.IsHamiltonian := by
  sorry

end OMA.S_mo_430834
