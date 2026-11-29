import FormalConjectures.OEIS.«167604»

/-!
# Chua's least-prime sequence

Kok Seng Chua posed the coverage question. Andrew R. Booker and Carl Pomerance,
"Squarefree smooth numbers and Euclidean prime generators", Theorem 1 and Corollary 8,
supply the residue representatives and the static square-root argument below. Their
result does not establish recurrence of a square along Chua's greedy orbit.
Reduction prepared by @astrobiopunk with OpenAI Codex.
-/

namespace OMA.R_OeisA167604_conjecture_R1

open OeisA167604

/-- At a prefix containing every smaller prime, a square root of the negative
prefix product forces a missing prime to be chosen next. The first seven
terms already contain the exceptional small primes of the residue theorem. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 7 ≤ m →
    (∀ q < p, q.Prime → ∃ i, 1 ≤ i ∧ i ≤ m ∧ a i = q) →
    (∃ x : ℕ, p ∣ x ^ 2 + product m) →
    (∃ i, 1 ≤ i ∧ i ≤ m ∧ a i = p) ∨ a (m + 1) = p

/-- For each prime, the negative prefix product is a square modulo that prime
at arbitrarily late stages. A zero square is allowed once the prime occurs. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ b : ℕ, ∃ m ≥ b, ∃ x : ℕ, p ∣ x ^ 2 + product m

theorem main : H1 → H2 → type_of% @OeisA167604.conjecture := by
  intro capture recur
  have coveredThrough : ∀ b : ℕ, ∃ n : ℕ,
      ∀ q < b, q.Prime → ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = q := by
    intro b
    induction b with
    | zero =>
      refine ⟨0, ?_⟩
      intro q hq
      omega
    | succ b ih =>
      obtain ⟨n, covered⟩ := ih
      by_cases prime : b.Prime
      · obtain ⟨m, hm, square⟩ := recur b prime (max n 7)
        have hn : n ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
        have h7 : 7 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
        have earlier : ∀ q < b, q.Prime → ∃ i, 1 ≤ i ∧ i ≤ m ∧ a i = q := by
          intro q hq hp
          obtain ⟨i, hi, hin, eq⟩ := covered q hq hp
          exact ⟨i, hi, Nat.le_trans hin hn, eq⟩
        refine ⟨m + 1, ?_⟩
        intro q hq hp
        by_cases same : q = b
        · subst q
          rcases capture b m prime h7 earlier square with old | found
          · obtain ⟨i, hi, him, eq⟩ := old
            exact ⟨i, hi, by omega, eq⟩
          · exact ⟨m + 1, by omega, Nat.le_refl _, found⟩
        · obtain ⟨i, hi, him, eq⟩ := earlier q (by omega) hp
          exact ⟨i, hi, by omega, eq⟩
      · refine ⟨n, ?_⟩
        intro q hq hp
        have ne : q ≠ b := fun eq => prime (eq ▸ hp)
        exact covered q (by omega) hp
  intro p hp
  obtain ⟨n, covered⟩ := coveredThrough (p + 1)
  obtain ⟨i, hi, _, eq⟩ := covered p (by omega) hp
  exact ⟨i, hi, eq⟩

end OMA.R_OeisA167604_conjecture_R1
