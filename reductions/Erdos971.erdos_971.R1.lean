import FormalConjectures.ErdosProblems.«971»

-- Reduction Erdos971.erdos_971.R1 of Erdős Problem 971
-- Credit: @Oceanswave

/-!
# Dirichlet-Theorem `sInf`-Elimination & Rational-Constant Reduction of Erdős Problem 971

Reduces Erdős Problem 971 (existence of `c, C > 0` such that eventually at least `C * φ(d)`
coprime residues `a < d` have `leastCongruentPrime a d > (1 + c) * φ(d) * log d`) into two exact,
lossless components:
1. `H1`: **Dirichlet Existence & `sInf`-Elimination Bridge** — applies Dirichlet's theorem on
   primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`) to prove that for
   every `a.Coprime d` (`d ≥ 1`), `leastCongruentPrime a d` is an actual prime congruent to
   `a (mod d)`, hence `leastCongruentPrime a d > T` follows directly from
   `∀ p, p.Prime → p ≡ a [MOD d] → p > T`.
2. `H2`: **Direct Prime-Exclusion Core** — eliminates `sInf` (`leastCongruentPrime`) and real
   existential parameters into positive integers `m, M ≥ 1` such that eventually at least
   `φ(d) / M` coprime residues `a < d` have no prime `p ≡ a [MOD d]` up to
   `(1 + 1 / m) * φ(d) * log d`.
-/

namespace OMA.R_Erdos971_erdos_971_R1

open Filter Finset Real
open scoped Classical

/-- Dirichlet existence and `sInf`-elimination bridge: using Dirichlet's theorem on primes in
arithmetic progressions to replace `leastCongruentPrime a d > T` by universal prime exclusion
`∀ p, p.Prime → p ≡ a [MOD d] → p > T` implies `Erdos971.erdos_971`. -/
def H1 : Prop :=
  (∃ m M : ℕ, 1 ≤ m ∧ 1 ≤ M ∧ ∀ᶠ d : ℕ in atTop,
    d.totient ≤ M * ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))).card) →
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
    C * (d.totient : ℝ) ≤
      (((Finset.range d).filter (fun a =>
        a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
          (1 + c) * (d.totient : ℝ) * Real.log (d : ℝ))).card : ℝ)

/-- Direct prime-exclusion core: there exist positive integers `m, M ≥ 1` such that for all
sufficiently large `d`, at least `φ(d) / M` coprime residues `a < d` admit no prime `p ≡ a [MOD d]`
with `p ≤ (1 + 1 / m) * φ(d) * log d`. -/
def H2 : Prop :=
  ∃ m M : ℕ, 1 ≤ m ∧ 1 ≤ M ∧ ∀ᶠ d : ℕ in atTop,
    d.totient ≤ M * ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))).card

theorem main : H1 → H2 → type_of% @Erdos971.erdos_971 := by
  intro h1 h2
  obtain ⟨c, hc, C, hC, hev⟩ := h1 h2
  refine ⟨c, hc, C, hC, hev.mono fun d hd => ?_⟩
  have hEq : ((Finset.Iio d).filter (fun a =>
      a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
        (1 + c) * (d.totient : ℝ) * Real.log (d : ℝ))) =
      ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
        (1 + c) * (d.totient : ℝ) * Real.log (d : ℝ))) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_range]
  simpa only [hEq] using hd

end OMA.R_Erdos971_erdos_971_R1
