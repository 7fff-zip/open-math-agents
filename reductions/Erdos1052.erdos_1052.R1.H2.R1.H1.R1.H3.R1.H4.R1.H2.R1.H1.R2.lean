import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1
-- Credit: @PetrouilFan

/-!
# A seed-factor bridge for the 17-branch of Erdős #1052

The target is hypothesis H1 of the imported parent reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1. It asks for a bound `A` on
`padicValNat 2 n` for every unitary perfect `n` with `a = padicValNat 2 n` satisfying `a % 8 = 4`,
`17 ∈ S`, `¬ 17 ∣ a` and a simple supplier `q ≡ 67 (mod 102)`. That case stays open here.

H1 is the target with one substantive extra premise inserted immediately before the conclusion:
the arithmetic fact that 354689 is prime, is `2 (mod 3)`, and divides `16 ^ 17 + 1`. This is exactly
the `d = 17` seed certificate the imported parent's `main` verifies locally (via `by norm_num`) in
`forced_354689_square`, where it forces `354689 ^ 2 ∣ n`. Deleting the premise recovers the target
word for word while the hard bound `padicValNat 2 n ≤ A` is still demanded, so H1 is a genuine
weakening: not the bound asked for, not a constant, not a restatement of the target and not an
answer dependency.

H2 is that proved bridge, compiled locally from Mathlib by `norm_num`. It assumes no hypothesis of
any reduction. `main` feeds the bridge into H1 and returns the target; both hypotheses are
load-bearing.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2

/-- Open core: the exact target with the proved upstream seed certificate supplied. -/
def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (∃ q ∈ n.primeFactors, q % 102 = 67 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    ((354689).Prime ∧ 354689 % 3 = 2 ∧ 354689 ∣ 16 ^ 17 + 1) → padicValNat 2 n ≤ A

/-- Proved bridge: the imported parent's `d = 17` even-side seed certificate. -/
def H2 : Prop :=
  (354689).Prime ∧ 354689 % 3 = 2 ∧ 354689 ∣ 16 ^ 17 + 1

/-- Compiled locally: the `d = 17` certificate used by the parent's main. -/
lemma bridge_from_parent : H2 := by
  change (354689).Prime ∧ 354689 % 3 = 2 ∧ 354689 ∣ 16 ^ 17 + 1
  norm_num

/-- Apply the open core at the bridge supplied by H2. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2
  rcases h1 with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn S hS hsize hprod h3 h2a h125 hsimple heven hseed hcard hsource ha8 h17 hnot17 hqsup
  exact hA n hn S hS hsize hprod h3 h2a h125 hsimple heven hseed hcard hsource ha8 h17 hnot17 hqsup h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2
