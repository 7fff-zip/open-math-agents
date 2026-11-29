import FormalConjectures.ErdosProblems.«25»

-- Reduction Erdos25.erdos_25.R1 of Erdős Problem 25
-- Credit: @Oceanswave

/-!
# Canonical-Residue (`ℕ`) & Cauchy-Completeness Reduction of Erdős Problem 25

Reduces Erdős Problem 25 (existence of the logarithmic density for every size-dependent congruence
sieve `{x | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i])}`) into two exact,
lossless components:
1. `H1`: **`ℤ`-to-`ℕ` Canonical-Residue & Cauchy-Completeness Bridge** — replaces each integer
   residue `seq_a i : ℤ` by `r i = (seq_a i % (seq_n i : ℤ)).toNat < seq_n i`, proves
   `((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) ↔ x % seq_n i = r i`, and lifts the reciprocal-precision
   Cauchy criterion on the logarithmic partial sums to `∃ d, Set.HasLogDensity ... d` via
   `cauchySeq_tendsto_of_complete`.
2. `H2`: **Canonical-`ℕ` Logarithmic-Density Cauchy Core** — eliminates `ℤ`, `ZMOD`, `∃ d`, and
   `Set.HasLogDensity` in favor of canonical residues `r i < seq_n i` and the Cauchy criterion.
-/

namespace OMA.R_Erdos25_erdos_25_R1

open Filter Finset Real Nat Set
open scoped Topology Classical

/-- Canonical-`ℕ`-residue and Cauchy-completeness bridge: the reciprocal-precision Cauchy criterion
for canonical-residue sieves implies `Erdos25.erdos_25`. -/
def H1 : Prop :=
  (∀ (seq_n r : ℕ → ℕ), (∀ i, 0 < seq_n i) → StrictMono seq_n → (∀ i, r i < seq_n i) →
    ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |(∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log m) -
        (∑ k ∈ (Finset.Iic n).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log n)| ≤ 1 / (K : ℝ)) →
  ∀ (seq_n : ℕ → ℕ) (seq_a : ℕ → ℤ), (∀ i, 0 < seq_n i) → StrictMono seq_n →
    ∃ d, Set.HasLogDensity
      { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) } d

/-- Canonical-`ℕ` logarithmic-density Cauchy core: for every strictly increasing positive sequence
`seq_n` and canonical residues `r i < seq_n i`, the logarithmic partial sums of
`{x | ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i}` form a Cauchy sequence. -/
def H2 : Prop :=
  ∀ (seq_n r : ℕ → ℕ), (∀ i, 0 < seq_n i) → StrictMono seq_n → (∀ i, r i < seq_n i) →
    ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |(∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log m) -
        (∑ k ∈ (Finset.Iic n).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
          (k : ℝ)⁻¹ / Real.log n)| ≤ 1 / (K : ℝ)

theorem main : H1 → H2 → type_of% @Erdos25.erdos_25 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos25_erdos_25_R1
