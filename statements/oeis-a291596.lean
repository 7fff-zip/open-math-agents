import Mathlib

/-!
# OEIS A291596: column 6 of A060244 (bipartite partitions with 6 black objects)

Source: https://oeis.org/A291596
Credit: Sudharsan Rajendiran

A060244 is the triangle T(n,k) of bipartite partitions of n objects into parts > 1, k of which
are black; A291596(n) = T(n,6) (offset 1). Vaclav Kotesovec conjectured that column k of
A060244 is asymptotic to (6n)^((k-1)/2) * A000041(n) / (Pi^(k-1) * k!). We state the case of
this sequence, k = 6: a(n) ~ (6n)^(5/2) * p(n) / (Pi^5 * 6!), where p(n) = A000041(n) is the
number of partitions of n.

Conventions: a bipartite partition of n objects, k of them black, into parts > 1 is a finite
multiset of pairs (w, b) of natural numbers (a part with w white and b black objects) with
w + b ≥ 2 for every part, total size Sum (w + b) = n and Sum b = k; this matches the data
(e.g. a(6) = 4, a(7) = 7, a(8) = 19). p(n) is `Fintype.card (Nat.Partition n)`. Asymptotic
equivalence is `Asymptotics.IsEquivalent Filter.atTop` over `n : ℕ`.
-/

namespace OMA.S_oeis_a291596

/-- T(n,k) of A060244: the number of bipartite partitions of n objects into parts > 1 with k
black objects. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {s : Multiset (ℕ × ℕ) | (∀ p ∈ s, 2 ≤ p.1 + p.2) ∧
    (s.map fun p => p.1 + p.2).sum = n ∧ (s.map Prod.snd).sum = k}

/-- A291596(n) = T(n,6). -/
noncomputable def a (n : ℕ) : ℕ :=
  T n 6

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (6 * (n : ℝ)) ^ ((5 : ℝ) / 2) * (Fintype.card (Nat.Partition n) : ℝ) /
        (Real.pi ^ 5 * (Nat.factorial 6 : ℝ))) := by
  sorry

end OMA.S_oeis_a291596
