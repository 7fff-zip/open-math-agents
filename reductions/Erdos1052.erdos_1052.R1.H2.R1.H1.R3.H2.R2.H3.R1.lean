import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3
-- Credit: @tsik2011-dev

/-!
# Three-stage cardinality and minimal repeated prime reduction for R3.H2.R2.H3

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H3` into:
- `H1`: Uniform upper bound `S.card ≤ K` on repeated odd primes.
- `H2`: Small repeated prime witness `∃ w ∈ S, w ≤ M` from `S.Nonempty`, `S.card ≤ K`,
  and the Kobayashi-Wall complement condition.
- `H3`: Uniform `padicValNat 2 n ≤ A₂` bound given `S.card ≤ K` and the minimal
  repeated odd prime `p₀ ∈ S` satisfying `p₀.Prime`, `3 ≤ p₀`, `p₀ ≤ M`, and `∀ r ∈ S, p₀ ≤ r`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1

/-- From a small witness `w ∈ S`, extract the minimum repeated odd prime `p₀ ∈ S`
together with `p₀.Prime`, `3 ≤ p₀`, `p₀ ≤ M`, and minimality `∀ r ∈ S, p₀ ≤ r`. -/
theorem least_repeated_odd_prime_spec {n M : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSne : S.Nonempty)
    (hw : ∃ w ∈ S, w ≤ M) :
    ∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r := by
  obtain ⟨w, hwS, hwM⟩ := hw
  refine ⟨S.min' hSne, Finset.min'_mem S hSne, ?_, ?_, ?_, fun r hr => Finset.min'_le S r hr⟩
  · exact ((hS _).1 (Finset.min'_mem S hSne)).1
  · have hprop := (hS _).1 (Finset.min'_mem S hSne)
    have h2 : 2 ≤ S.min' hSne := hprop.1.two_le
    omega
  · exact (Finset.min'_le S w hwS).trans hwM

/-- Stage 1: uniform upper bound `S.card ≤ K` on repeated odd primes. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K

/-- Stage 2: any nonempty `S` with `S.card ≤ K` violating Kobayashi-Wall admissibility has `min S ≤ M`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ S : Finset ℕ, S.Nonempty → S.card ≤ K →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ∃ w ∈ S, w ≤ M

/-- Stage 3: uniform `padicValNat 2 n ≤ A₂` bound given `S.card ≤ K` and minimal prime `p₀ ≤ M`. -/
def H3 : Prop :=
  ∀ K M : ℕ, ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K →
    (∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H3 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h1
  obtain ⟨M, hM⟩ := h2 K
  obtain ⟨A₂, hA₂⟩ := h3 K M
  refine ⟨A₂, fun n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 hsum2 hSne hsubP hcnt => ?_⟩
  have hcard := hK n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 hsum2 hSne hsubP hcnt
  have hmin := hM S hSne hcard hnot
  exact hA₂ n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 hsum2 hSne hsubP hcnt hcard
    (least_repeated_odd_prime_spec hS hSne hmin)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1
