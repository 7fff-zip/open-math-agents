import Mathlib

/-!
# Balog-Szemerédi-Gowers with a q-norm, q > 2

Source: https://mathoverflow.net/questions/239094

Credit: @max-otc

The question asks whether some q > 2 and some constant C (depending only on q) exist such that the
Balog-Szemerédi-Gowers conclusion holds under the hypothesis
‖1_A * 1_B‖_q ≥ K⁻¹ ‖1_A‖_1 ‖1_B‖_q, for A, B ⊆ ZMod n with |A| = |B|.
Conventions: counting measure on ZMod n, and (1_A * 1_B)(x) = #{(a,b) ∈ A×B : a+b = x}.
So ‖1_A‖_1 = |A| and ‖1_B‖_q = |B|^(1/q). K ≥ 1 is real, and A is nonempty.
The conclusion is: there are A' ⊆ A and B' ⊆ B with |A'| ≥ K^(-C)|A|, |B'| ≥ K^(-C)|B|,
and |A'+B'| ≤ K^C |B'|. The statement below is the existential claim, as the question is asked.
-/

namespace OMA.S_mo_239094

/-- The convolution of the indicators of A and B at x, with counting measure. -/
def conv {n : ℕ} [NeZero n] (A B : Finset (ZMod n)) (x : ZMod n) : ℝ :=
  ((Finset.univ.filter fun p : ZMod n × ZMod n => p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = x).card : ℝ)

/-- The q-norm of the convolution of the indicators of A and B. -/
noncomputable def convNorm {n : ℕ} [NeZero n] (q : ℝ) (A B : Finset (ZMod n)) : ℝ :=
  (∑ x : ZMod n, (conv A B x) ^ q) ^ (1 / q)

/-- The sumset A' + B' as a finset. -/
def sumset {n : ℕ} [NeZero n] (A B : Finset (ZMod n)) : Finset (ZMod n) :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

theorem main : ∃ q : ℝ, 2 < q ∧ ∃ C : ℝ, ∀ (n : ℕ) [NeZero n] (A B : Finset (ZMod n)) (K : ℝ),
    1 ≤ K → A.Nonempty → A.card = B.card →
    K⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ (1 / q) ≤ convNorm q A B →
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      K ^ (-C) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      K ^ (-C) * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
      ((sumset A' B').card : ℝ) ≤ K ^ C * (B'.card : ℝ) := by
  sorry

end OMA.S_mo_239094
