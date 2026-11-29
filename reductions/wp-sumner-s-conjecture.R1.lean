import OMAStatements.S_wp_sumner_s_conjecture

/-!
# Sumner's universal tournament conjecture: split off directed paths

H1 is the case where the oriented tree is a directed path. By Rédei's theorem every tournament
has a Hamiltonian directed path; on `2n - 2 ≥ n` vertices its first `n` vertices carry the path.
H2 is the remaining case: oriented trees that are not directed paths.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_sumner_s_conjecture_R1

open OMA.S_wp_sumner_s_conjecture

/-- The oriented tree is a directed path. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (∃ g : Fin n ≃ Fin n, ∀ x y, O x y ↔ (g y : ℕ) = g x + 1) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

/-- The remaining case: oriented trees that are not directed paths. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (¬ ∃ g : Fin n ≃ Fin n, ∀ x y, O x y ↔ (g y : ℕ) = g x + 1) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

theorem main : H1 → H2 → type_of% @OMA.S_wp_sumner_s_conjecture.main := by
  intro h1 h2 n hn T hT O hO
  by_cases h : ∃ g : Fin n ≃ Fin n, ∀ x y, O x y ↔ (g y : ℕ) = g x + 1
  · exact h1 n hn T hT O hO h
  · exact h2 n hn T hT O hO h

end OMA.R_wp_sumner_s_conjecture_R1
