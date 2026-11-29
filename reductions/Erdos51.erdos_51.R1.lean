import FormalConjectures.ErdosProblems.«51»

-- Reduction Erdos51.erdos_51.R1 of Erdős Problem 51
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Unbounded-Least-Preimage Reduction of Erdős Problem 51

Reduces Erdős Problem 51 (existence of an infinite set `A ⊆ ℕ` whose least totient preimages
`n(a) = min {m | φ(m) = a}` satisfy `n(a) / a → ∞` as `a → ∞` in `A`) into two exact, lossless
components:
1. `H1`: **Recursive Strictly-Increasing Sequence Extraction & Subtype-`Filter` Bridge** — proves
   that unbounded ratios `K * a ≤ m` among least totient preimages force arbitrarily large `a`
   (since only finitely many `a ≤ B` exist, bounding `sInf (φ ⁻¹' {a})` on `[0, B]`), recursively
   extracts a strictly increasing sequence `seq : ℕ → ℕ` with `j * seq j ≤ sInf (φ ⁻¹' {seq j})`,
   and transfers this to `A = Set.range seq` with `Tendsto (n a / a) atTop atTop`.
2. `H2`: **Pure-`ℕ` Least-Preimage Ratio Core** — eliminates `Set ℕ`, `Set.Infinite`, subtype
   `A → ℕ`, `IsLeast`, `ℝ`, and subtype `Filter.atTop`: for every `K : ℕ`, there exist `a > 0`
   and `m` with `φ m = a`, `K * a ≤ m`, and `∀ k, φ k = a → m ≤ k`.
-/

namespace OMA.R_Erdos51_erdos_51_R1

open Filter
open scoped Nat Classical

/-- Recursive strictly-increasing sequence extraction and subtype-filter bridge: unbounded
least-preimage totient ratios `K * a ≤ m` imply `Erdos51.erdos_51`. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k) →
  ∃ A : Set ℕ, ∃ n : A → ℕ,
    A.Infinite ∧
    (∀ a : A, IsLeast (φ ⁻¹' {(a : ℕ)}) (n a)) ∧
    Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop

/-- Pure-`ℕ` least-preimage ratio core: for every `K : ℕ`, there exist `a > 0` and a least
totient preimage `m` of `a` (`φ m = a` and `∀ k, φ k = a → m ≤ k`) satisfying `K * a ≤ m`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ a m : ℕ, 0 < a ∧ φ m = a ∧ K * a ≤ m ∧ ∀ k : ℕ, φ k = a → m ≤ k

theorem main : H1 → H2 → type_of% @Erdos51.erdos_51 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos51_erdos_51_R1
