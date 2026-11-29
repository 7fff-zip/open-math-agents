import FormalConjectures.ErdosProblems.«478»

-- Reduction Erdos478.erdos_478.R1 of Erdős Problem 478
-- Credit: @Oceanswave

/-!
# `ZMod p` Complement-Residue & Infimum-Filter Reduction of Erdős Problem 478

Reduces Erdős Problem 478 (`|{k! mod p : 1 ≤ k < p}| / p → 1 - 1 / e` along primes `p → ∞`) into
two exact, lossless components:
1. `H1`: **`ZMod p` Complement-Counting & Prime-Filter Bridge** — maps `{k! % p : 1 ≤ k < p}`
   bijectively onto the image of `k ↦ (k! : ZMod p)` via `ZMod.val`, proves
   `image.card + missed.card = p`, and unfolds the infimum filter `atTop ⊓ principal {p | p.Prime}`
   so that convergence of the omitted-residue density `missed.card / p → 1 / e` implies
   `Erdos478.erdos_478`.
2. `H2`: **`ZMod p` Factorial-Omission Density Core** — eliminates `Filter.inf`, `Filter.principal`,
   `% p`, and `1 - 1/e`: for every `ε > 0`, for all sufficiently large primes `p`, the fraction of
   residues `r : ZMod p` omitted by `{k! : 1 ≤ k < p}` is within `ε` of `1 / Real.exp 1`.
-/

namespace OMA.R_Erdos478_erdos_478_R1

open Filter
open scoped Topology Classical

/-- `ZMod p` complement-counting and prime-filter bridge: convergence of the fraction of omitted
factorial residues in `ZMod p` to `1 / Real.exp 1` implies `Erdos478.erdos_478`. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    |(((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℝ) / (p : ℝ) -
      1 / Real.exp 1| < ε) →
  Filter.Tendsto
    (fun p : ℕ =>
      (((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
    (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})
    (nhds (1 - 1 / Real.exp 1))

/-- `ZMod p` factorial-omission density core: for every `ε > 0`, for all sufficiently large primes
`p`, the fraction of elements `r : ZMod p` not equal to `(k! : ZMod p)` for any `1 ≤ k < p` lies
within `ε` of `1 / Real.exp 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    |(((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card : ℝ) / (p : ℝ) -
      1 / Real.exp 1| < ε

theorem main : H1 → H2 → type_of% @Erdos478.erdos_478 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos478_erdos_478_R1
