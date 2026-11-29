import OMAStatements.S_oeis_a046927
import Mathlib

-- Reduction oeis-a046927.R1 of A046927: Lemoine's conjecture, and the odd n for which no
-- representation n = p + 2q has n + 2p or n + 2q prime are exactly 1, 3, 5, 59, 151.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A046927 to Lemoine's conjecture and odd n > 151
Credit: @loopstudioapp

Proved here, by a finite check: 1, 3, 5, 59 and 151 have the property (every representation
n = p + 2q has q < 76, and none gives a prime n + 2p or n + 2q), and every other odd n < 152
has a representation with n + 2p or n + 2q prime.
Left: Lemoine's conjecture (H1), and that no odd n > 151 has the property (H2).
-/

namespace OMA.R_oeis_a046927_R1

def H1 : Prop := ∀ n : ℕ, 5 < n → Odd n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q

def H2 : Prop := ∀ n : ℕ, 151 < n → Odd n → ¬ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q →
    n = p + 2 * q → ¬ Nat.Prime (n + 2 * p) ∧ ¬ Nat.Prime (n + 2 * q)

lemma good_table : ∀ n ∈ ({1, 3, 5, 59, 151} : Finset ℕ), ∀ q < 76,
    (2 * q < n ∧ Nat.Prime (n - 2 * q) ∧ Nat.Prime q) →
      ¬ Nat.Prime (n + 2 * (n - 2 * q)) ∧ ¬ Nat.Prime (n + 2 * q) := by
  decide +kernel

lemma bad_table : ∀ n < 152, (n % 2 = 1 ∧ n ≠ 1 ∧ n ≠ 3 ∧ n ≠ 5 ∧ n ≠ 59 ∧ n ≠ 151) →
    ∃ q < 76, 2 * q < n ∧ Nat.Prime (n - 2 * q) ∧ Nat.Prime q ∧
      (Nat.Prime (n + 2 * (n - 2 * q)) ∨ Nat.Prime (n + 2 * q)) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046927.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hodd, hall⟩
    by_contra hc
    push_neg at hc
    by_cases hn : 151 < n
    · exact h2 n hn hodd hall
    · push_neg at hn
      have h2n : n % 2 = 1 := Nat.odd_iff.mp hodd
      obtain ⟨q, _, hq2, hp, hq, hpr⟩ := bad_table n (by omega)
        ⟨h2n, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
      have := hall (n - 2 * q) q hp hq (by omega)
      rcases hpr with h | h
      · exact this.1 h
      · exact this.2 h
  · intro hmem
    have hmem' : n ∈ ({1, 3, 5, 59, 151} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem
    refine ⟨?_, ?_⟩
    · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro p q hp hq he
      have hq76 : q < 76 := by
        have := hp.two_le
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
      have hpe : p = n - 2 * q := by omega
      have := good_table n hmem' q hq76 ⟨by have := hp.two_le; omega, hpe ▸ hp, hq⟩
      rw [← hpe] at this
      exact this

end OMA.R_oeis_a046927_R1
