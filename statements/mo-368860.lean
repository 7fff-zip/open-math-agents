import Mathlib

/-!
# Words that give rise to an enumeration of elements of the symmetric group

Source: https://mathoverflow.net/questions/368860/words-that-give-rise-to-an-enumeration-of-elements-of-the-symmetric-group
Credit: @xor2k

The question (MathOverflow 368860) reads:
  Let $\mathbb{S}_m$ be the symmetric group on $m$ letters. Let $n=m-1$. Let
  $\mathbf{w}=a_1\cdots a_r$ be a word on the alphabet $\{1,\ldots,n\}$. We say that $\mathbf{w}$
  gives rise to an enumeration of elements of the symmetric group $\mathbb{S}_m$ if
  $1,s_{a_r},s_{a_{r-1}}s_{a_r},\ldots,s_{a_2}\cdots s_{a_r},s_{a_1}\cdots s_{a_r}$ are all
  distinct elements of the symmetric group $\mathbb{S}_m$.
  For example, $32323132323132323$ gives rise to an enumeration of elements of the symmetric
  group $\mathbb{S}_4$, and I think it is (one of) the longest possible such words.
  Q. What is the length $r(n)$ of the longest word which gives rise to an enumeration of
  elements of the symmetric group $\mathbb{S}_m$. Is it always possible to find such a word of
  length $m!$, or only for $\mathbb{S}_3$?

What is stated: the yes-or-no part of Q, answered YES: for every `m ≥ 1` there is a word that
enumerates all `m!` elements of `S_m`. Together with the trivial bound (a word of length `r`
lists `r + 1` distinct elements, so `r + 1 ≤ m!`) this gives `r(n) = m! - 1`; the bound is not
stated. The example and the guess that it is longest are not stated (the guess is false for
`S_4`, which has such words of length 23, found by a computer search before formalizing).

Where it is settled: the page has no answer post. The positive answer is the classical fact
that the Cayley graph of `S_m` for the adjacent transpositions (the permutohedron) has a
Hamilton path, e.g. the Steinhaus-Johnson-Trotter order.

Reading choices (to be checked by a reviewer):
* Length. A word of length `r` lists the `r + 1` elements `1, s_{a_r}, ..., s_{a_1}⋯s_{a_r}`, so
  a word of length exactly `m!` would list `m! + 1` distinct elements of a group of order `m!`,
  which is impossible for every `m`, including `m = 3` where the asker expects a positive
  answer. The question is therefore read as asking for a word that enumerates all `m!` elements,
  i.e. a word of length `m! - 1`.
* `s_a` is the adjacent transposition `(a a+1)`, the standard Coxeter generator of `S_m`.
  `S_m` is `Equiv.Perm (Fin (n + 1))` with `n = m - 1`; the letter `a ∈ {1, ..., n}` is the
  element `a - 1` of `Fin n`, and `s_a` swaps the points `a - 1` and `a` of `Fin (n + 1)`
  (the shift by one only renames the letters). Products are composition of permutations.
* The listed elements are the products of the suffixes `a_k ⋯ a_r` of the word, `k = 1, ...,
  r + 1` (the empty suffix gives `1`); in Lean they are the products of `w.drop k` for
  `k = 0, ..., r`, and distinctness is `List.Nodup`.
* `m` ranges over all `m ≥ 1`, i.e. all `n : ℕ` (for `m = 1` the empty word works).
-/

namespace OMA.S_mo_368860

/-- The adjacent transposition `s_{a+1}` of `S_{n+1}`, for the letter `a : Fin n` (standing for
`a + 1 ∈ {1, ..., n}`): it swaps the points `a` and `a + 1` of `Fin (n + 1)`. -/
def sgen (n : ℕ) (a : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap a.castSucc a.succ

/-- The word `w = a_1 ⋯ a_r` gives rise to an enumeration of elements of `S_{n+1}`: the products
`s_{a_k} ⋯ s_{a_r}` of its suffixes (`k = 1, ..., r + 1`, the empty suffix giving `1`) are
pairwise distinct. -/
def GivesEnumeration (n : ℕ) (w : List (Fin n)) : Prop :=
  ((List.range (w.length + 1)).map fun k => ((w.drop k).map (sgen n)).prod).Nodup

/-- For every `m = n + 1 ≥ 1` there is a word of length `m! - 1` that gives rise to an
enumeration of all `m!` elements of `S_m`. -/
theorem main :
    ∀ n : ℕ, ∃ w : List (Fin n), w.length = (n + 1).factorial - 1 ∧ GivesEnumeration n w := by
  sorry

end OMA.S_mo_368860
