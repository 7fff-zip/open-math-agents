import OMAStatements.S_oeis_a106044

/-!
# Reduction of A106044 (distance from the n-th prime to the next square)

Let `p < p'` be consecutive odd primes with `s = ⌊√p⌋`, `t = ⌊√p'⌋`.
If `t = s`, both lie below `(s+1)^2`, so `a` decreases by the even gap `p' - p` and the sum
`2(s+1)^2 - p - p'` is even: the equivalence holds. If `t = s + 1`, then
`a(n+1) - a(n) = 2s + 3 - (p' - p)` and the sum is odd, so the equivalence is the gap bound
`p' - p < 2s + 3` (`H2`). The case `t ≥ s + 2` would leave the interval
`[(s+1)^2, (s+2)^2)` without primes, which `H1` (a form of Legendre's conjecture) excludes.
-/

namespace OMA.R_oeis_a106044_R1

open OMA.S_oeis_a106044

/-- Consecutive primes never skip a whole interval between consecutive squares. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    Nat.sqrt (Nat.nth Nat.Prime n) + 2 ≤ Nat.sqrt (Nat.nth Nat.Prime (n + 1)) → False

/-- A prime gap crossing one square `(s+1)^2` is shorter than `2s + 3`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    Nat.sqrt (Nat.nth Nat.Prime (n + 1)) = Nat.sqrt (Nat.nth Nat.Prime n) + 1 →
    Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime n + 2 * Nat.sqrt (Nat.nth Nat.Prime n) + 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a106044.main := by
  intro h1 h2 n hn
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := hmono (Nat.lt_succ_self n)
  have hp3 : 3 ≤ Nat.nth Nat.Prime n := by
    have := hmono.monotone hn
    rwa [Nat.nth_prime_one_eq_three] at this
  have hpo : Nat.nth Nat.Prime n % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.prime_nth_prime n).odd_of_ne_two (by omega))
  have hpo' : Nat.nth Nat.Prime (n + 1) % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.prime_nth_prime (n + 1)).odd_of_ne_two (by omega))
  have hs1 := Nat.lt_succ_sqrt (Nat.nth Nat.Prime n)
  have ht1 := Nat.lt_succ_sqrt (Nat.nth Nat.Prime (n + 1))
  have ht0 := Nat.sqrt_le' (Nat.nth Nat.Prime (n + 1))
  have hst := Nat.sqrt_le_sqrt hlt.le
  have hH2 := h2 n hn
  have hH1 := h1 n hn
  unfold a
  generalize Nat.nth Nat.Prime n = p at *
  generalize Nat.nth Nat.Prime (n + 1) = q at *
  generalize hs : Nat.sqrt p = s at *
  generalize ht : Nat.sqrt q = t at *
  simp only [Nat.succ_eq_add_one] at hs1 ht1
  rw [Nat.odd_iff]
  rcases (by omega : t = s ∨ t = s + 1 ∨ s + 2 ≤ t) with h | h | h
  · subst h
    have e : (t + 1) ^ 2 = (t + 1) * (t + 1) := sq _
    rw [e]
    generalize (t + 1) * (t + 1) = A at *
    constructor <;> intro <;> omega
  · subst h
    have hg := hH2 rfl
    have e1 : (s + 1) ^ 2 = (s + 1) * (s + 1) := sq _
    have e2 : (s + 1 + 1) ^ 2 = (s + 1) * (s + 1) + 2 * s + 3 := by ring
    have e3 : (s + 1) ^ 2 ≤ q := ht0
    rw [e1] at e3
    rw [e1, e2]
    generalize (s + 1) * (s + 1) = A at *
    constructor <;> intro <;> omega
  · exact (hH1 h).elim

end OMA.R_oeis_a106044_R1
