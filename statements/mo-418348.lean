import Mathlib

/-! MathOverflow 418348. For positive weights it suffices to test the
mean on the square-length prefixes of the given path. -/
namespace OMA.S_mo_418348

open Filter
open scoped Topology

def weightSum {V : Type*} (w : V → V → ℝ) (p : ℕ → V) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, w (p i) (p (i + 1))

theorem main :
    ∀ (V : Type*) (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V),
      (∀ x y, E x y → 0 < w x y) → (∀ i, E (p i) (p (i + 1))) →
      ∀ L : ℝ,
      Tendsto (fun n : ℕ => weightSum w p n / n) atTop (𝓝 L) ↔
      Tendsto (fun k : ℕ => weightSum w p (k ^ 2) / (k : ℝ) ^ 2) atTop (𝓝 L) := by sorry

end OMA.S_mo_418348
