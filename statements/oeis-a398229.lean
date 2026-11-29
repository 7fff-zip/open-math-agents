import Mathlib

/-!
# OEIS A398229: the Mesirov-Sweet conjecture on continuants over GF(2)

Source: https://oeis.org/A398229
Credit: Sudharsan Rajendiran

A398229(n) is the number of ordered pairs of finite sequences of polynomials over GF(2), each
polynomial of degree 1 or 2 and each sequence of total degree `n`, having the same continuant; that
is, `a(n) = Σ_g N(g)^2` over monic `g` of degree `n`, where `N(g)` is the number of ways of writing
`g` as a continuant `K(a_1, ..., a_k)` with every `a_i` of degree 1 or 2. The entry recalls the
conjecture of Mesirov and Sweet (1987) that `N(g) > 0` for every monic `g`: every monic polynomial
over GF(2) is a continuant of polynomials of degree 1 or 2 (a function field analog of Zaremba's
conjecture). This is the statement below.

Conventions: the continuant of a list is computed with the pair recursion of the Python program of
the entry: `aux [] = (1, 0)` and `aux (a :: l) = (a * p + q, p)` where `(p, q) = aux l`, and the
continuant is the first component (continuants are invariant under reversing the list, so the
reading order does not matter). The empty list has continuant 1, the unique monic polynomial of
degree 0. We checked that this recursion reproduces the listed terms for `n ≤ 14`.
-/

namespace OMA.S_oeis_a398229

open Polynomial

/-- The pair `(K(l), K(l without its first entry))` of continuants. -/
noncomputable def aux : List (ZMod 2)[X] → (ZMod 2)[X] × (ZMod 2)[X]
  | [] => (1, 0)
  | a :: l => (a * (aux l).1 + (aux l).2, (aux l).1)

/-- The continuant of a list of polynomials. -/
noncomputable def cont (l : List (ZMod 2)[X]) : (ZMod 2)[X] := (aux l).1

theorem main : ∀ g : (ZMod 2)[X], g.Monic →
    ∃ l : List (ZMod 2)[X], (∀ q ∈ l, q.natDegree = 1 ∨ q.natDegree = 2) ∧ cont l = g := by
  sorry

end OMA.S_oeis_a398229
