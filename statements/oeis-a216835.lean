import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic

/-!
# A216835: The limiting ratio of a Fibonacci–Goldbach sequence

Source: https://oeis.org/A216835 (Vladimir Shevelev)
Credit: @Alienchisel

The sequence starts with 5 and 7, indexed here from zero. Each subsequent
term is the largest prime whose difference from the sum of the previous
two terms is also prime. The conjecture says that the sequence is defined
for every index and that the ratio of consecutive terms tends to the golden ratio.
-/

namespace OMA.S_oeis_a216835

/-- The larger prime in the Goldbach partition with the largest prime summand. -/
def IsLargestGoldbachSummand (s p : ℕ) : Prop :=
  IsGreatest {q : ℕ | q < s ∧ q.Prime ∧ (s - q).Prime} p

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 5 ∧ a 1 = 7 ∧
      (∀ n : ℕ, IsLargestGoldbachSummand (a n + a (n + 1)) (a (n + 2))) ∧
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ))
        Filter.atTop (nhds ((1 + Real.sqrt 5) / 2)) := by
  sorry

end OMA.S_oeis_a216835
