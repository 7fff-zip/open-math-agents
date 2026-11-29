import Mathlib

/-!
# A080200: numbers not occurring as differences of Mian-Chowla terms

Source: https://oeis.org/A080200
Credit: @gaudinfrederic

Definition (OEIS): numbers that do not occur as differences between
terms of the Mian-Chowla sequence `A005282` (`a(1) = 1`; thereafter
`a(n)` is the smallest number `> a(n-1)` such that the pairwise sums
of elements are all distinct - a `B_2` sequence).

Conjecture (verbatim in the entry): "Terms are only conjectures.
Elements might be eliminated by higher terms of A005282, which was
checked up to 4*10^6." `main` states the conjectural content: every
listed term is indeed not a difference of two Mian-Chowla terms.

## Encoding

* `B2At g m`: the partial sums `g i + g j`, `i ≤ j ≤ m`, are all
  distinct, the `B_2` condition on the first `m` indices.
* `MC a`: `a` is the Mian-Chowla sequence - `a 0 = 1` and `a (n+1)`
  is the least `x > a n` preserving `B_2` on the extended index range
  (the extension sequence takes the value `x` at index `n+1`).
  `IsLeast` on the candidate set pins down `a` uniquely.
* `main`: for this `a`, no listed term equals `a j - a i` with
  `i < j`. Since `a` is strictly increasing, `a j - a i` is the
  positive difference `|a j - a i|`.
-/

namespace OMA.S_oeis_a080200

/-- The `B_2` (Sidon) condition on the first `m` values of `g`: all
pairwise sums `g i + g j` with `i ≤ j ≤ m` are distinct. -/
def B2At (g : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i j k l : ℕ, i ≤ j → j ≤ m → k ≤ l → l ≤ m →
    g i + g j = g k + g l → i = k ∧ j = l

/-- `a` is the Mian-Chowla sequence: `a 0 = 1` and each `a (n+1)` is
the least `x > a n` such that the sequence extended by `x` still
satisfies `B_2` through index `n + 1`. -/
def MC (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ,
    IsLeast {x : ℕ | a n < x ∧
        B2At (fun i => if i ≤ n then a i else x) (n + 1)}
      (a (n + 1))

/-- The conjecture in A080200: each listed term is conjectured never
to occur as a difference of two terms of the Mian-Chowla
sequence. -/
theorem main :
    ∀ a : ℕ → ℕ, MC a →
      ∀ d ∈ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150,
        152, 154, 156, 162, 163, 165, 170, 176, 184, 188, 198, 205, 214,
        215, 217, 220, 222, 228, 234, 235, 240, 246, 252, 255, 263, 266,
        267, 268, 274, 276, 279, 281, 287, 290, 291, 294, 297, 302} :
          Finset ℕ),
        ¬ ∃ i j : ℕ, i < j ∧ a j - a i = d := by
  sorry

end OMA.S_oeis_a080200
