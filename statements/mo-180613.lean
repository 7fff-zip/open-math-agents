import Mathlib

/-!
# A result on absolute mean of a stopped supermartingale

Source: https://mathoverflow.net/questions/180613
Credit: @xor2k

The question text was taken from the catalogue copy of the post (the full cached page was not
available); the posing sentences read:
  Let (X_n, F_n), n ≥ 0 be a super martingale and T an {F_n}-stopping time a.s. bounded by
  N < ∞. Show that E[|X_T|] ≤ 3 max_{n ≤ N} E[|X_n|]

What is stated: the claim as posed, for every real supermartingale on a probability space and
every stopping time that is almost surely at most N.

Reading choices:
* Real valued process X : ℕ → Ω → ℝ on a probability space (Ω, μ) (E is expectation), with a
  filtration indexed by ℕ (n ≥ 0); supermartingale is Mathlib `Supermartingale` (adapted,
  integrable, E[X_j | F_i] ≤ X_i a.s. for i ≤ j).
* Stopping time: Mathlib `IsStoppingTime`, with values in ℕ∞; a.s. bounded by N is
  ∀ᵐ ω, T ω ≤ N, as written (this contains the everywhere bounded case).
* X_T is `stoppedValue X T`; E[|X_T|] is the Bochner integral of |X_T|.
* max_{n ≤ N} E[|X_n|] is the maximum over n = 0, ..., N.

Disclosure: the answers on the source page were not available (no cached copy); it is not
known here whether an answer on the page already settles the question.
-/

namespace OMA.S_mo_180613

open MeasureTheory

/-- E|X_T| ≤ 3 max_{n ≤ N} E|X_n| for a supermartingale X and a stopping time T ≤ N a.s. -/
theorem main : ∀ {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (T : Ω → ℕ∞) (N : ℕ),
    Supermartingale X ℱ μ → IsStoppingTime ℱ T → (∀ᵐ ω ∂μ, T ω ≤ N) →
    ∫ ω, |stoppedValue X T ω| ∂μ ≤
      3 * (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun n => ∫ ω, |X n ω| ∂μ) := by
  sorry

end OMA.S_mo_180613
