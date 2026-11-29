import Mathlib

/-!
# OEIS A117729: cyclic groups whose iterated automorphism groups reach the trivial group

Source: https://oeis.org/A117729
Credit: Sudharsan Rajendiran

A117729 lists the orders `k` of the cyclic groups `C_k` for which iterating `G ↦ Aut(G)` starting
at `C_k` eventually reaches the trivial group. Since `Aut(C_m)` is the unit group of `ZMod m`, of
order `phi(m)`, the entry (Jianing Song, Oct 2019) characterizes the terms as the `k` for which
every iterate `k, phi(k), phi(phi(k)), ...` has a primitive root (lies in A033948), i.e. every
unit group `(ZMod (phi^[i] k))ˣ` is cyclic; we use this characterization as the definition.
Peter Schorn (Apr 2021) conjectures: if A003434(k) = A185816(k), i.e. the number of iterations of
Euler's phi needed to reach 1 equals the number of iterations of the Carmichael lambda function
needed to reach 1, then `k` is a term. We state this for all `k ≥ 1`.

Conventions: the Carmichael function is `lambda n = Monoid.exponent (ZMod n)ˣ`; the iteration counts
are `sInf {i | f^[i] k = 1}`.
-/

namespace OMA.S_oeis_a117729

/-- Membership in A117729: every iterate `phi^[i] k` has a primitive root, i.e. the unit group of
`ZMod (phi^[i] k)` is cyclic. -/
def InSeq (k : ℕ) : Prop :=
  ∀ i : ℕ, IsCyclic (ZMod (Nat.totient^[i] k))ˣ

/-- The Carmichael lambda function: the exponent of the unit group of `ZMod n`. -/
noncomputable def carmichael (n : ℕ) : ℕ := Monoid.exponent (ZMod n)ˣ

/-- A003434(k): the number of iterations of Euler's phi needed to reach 1. -/
noncomputable def phiSteps (k : ℕ) : ℕ := sInf {i : ℕ | Nat.totient^[i] k = 1}

/-- A185816(k): the number of iterations of the Carmichael lambda function needed to reach 1. -/
noncomputable def lambdaSteps (k : ℕ) : ℕ := sInf {i : ℕ | carmichael^[i] k = 1}

theorem main : ∀ k : ℕ, 1 ≤ k → phiSteps k = lambdaSteps k → InSeq k := by
  sorry

end OMA.S_oeis_a117729
