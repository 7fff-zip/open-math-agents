import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2

/-!
# Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R2.H2

We unconditionally close every chain hitting `{2, 3, q}` and force evenness of all multipliers:
1. If `f 0 = 2`, then `f 0 ∉ P` directly (`k = 0, A = 0`).
2. If `f 0 = 3` or `f 1 = 3`, then `3 ∈ S` gives `3 ∉ P` (`k = 1, A = 0`).
3. If `∃ j, f j = q`, then `q ∈ S` gives `f j ∉ P` (`k = j, A = 0`).
4. Otherwise `5 ≤ f 0` (so `5 ≤ f j` for all `j`), `∀ j, f j ≠ q`, and since `f j` and `f (j + 1)`
   are odd primes, `f (j + 1) + 1 = m j * f j` forces `2 ∣ m j`, `2 ≤ m j`, and `2 ≤ M`.

We then split the remaining multiplier sequence `m` into two disjoint regimes:
- `H1`: every `m j` is a power of `2` (`∀ j, ∃ a, 1 ≤ a ∧ m j = 2 ^ a`).
- `H2`: some `m j` has an odd prime divisor (`∃ j, ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ m j`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2_H2_R1

open scoped Classical

private lemma two_dvd_multiplier {f m : ℕ → ℕ}
    (hf5 : ∀ j, 5 ≤ f j) (hprime : ∀ j, (f j).Prime)
    (hrec : ∀ j, f (j + 1) + 1 = m j * f j) (j : ℕ) :
    2 ∣ m j ∧ 2 ≤ m j := by
  have h1 : f (j + 1) ≠ 2 := by have := hf5 (j + 1); omega
  have h0 : f j ≠ 2 := by have := hf5 j; omega
  have hodd1 : Odd (f (j + 1)) := (hprime (j + 1)).odd_of_ne_two h1
  have hodd0 : Odd (f j) := (hprime j).odd_of_ne_two h0
  have heven : 2 ∣ f (j + 1) + 1 := by
    obtain ⟨k, hk⟩ := hodd1
    exact ⟨k + 1, by omega⟩
  rw [hrec j] at heven
  have hcop : Nat.Coprime 2 (f j) := (Nat.coprime_primes Nat.prime_two (hprime j)).mpr h0.symm
  have hdvd : 2 ∣ m j := hcop.dvd_of_dvd_mul_right heven
  have hm0 : m j ≠ 0 := by
    intro hm
    have hrecj := hrec j
    rw [hm, zero_mul] at hrecj
    omega
  have hge2 : 2 ≤ m j := Nat.le_of_dvd (by omega) hdvd
  exact ⟨hdvd, hge2⟩

private lemma pow_two_or_odd_prime_dvd {n : ℕ} (hn2 : 2 ≤ n) :
    (∃ a : ℕ, 1 ≤ a ∧ n = 2 ^ a) ∨ (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ n) := by
  set a := n.factorization 2
  set u := n / 2 ^ a
  have hn0 : n ≠ 0 := by omega
  have hdvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have heq : 2 ^ a * u = n := Nat.mul_div_cancel' hdvd
  have hnot2 : ¬ 2 ∣ u := by
    intro h2
    have hpow : 2 ^ (a + 1) ∣ n := by
      rw [pow_succ, ← heq]
      exact Nat.mul_dvd_mul_left (2 ^ a) h2
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow
    omega
  by_cases hu1 : u = 1
  · left
    rw [hu1, mul_one] at heq
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := by omega
      rw [this, pow_zero] at heq
      omega
    exact ⟨a, ha1, heq.symm⟩
  · right
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heq; omega
    obtain ⟨r, hrp, hru⟩ := Nat.exists_prime_and_dvd hu1
    have hr2 : r ≠ 2 := fun h => hnot2 (h ▸ hru)
    exact ⟨r, hrp, hr2, hru.trans ⟨2 ^ a, by rw [mul_comm, heq]⟩⟩

/-- Pure power-of-two multiplier chain (`∀ j, ∃ a, 1 ≤ a ∧ m j = 2 ^ a`), with `5 ≤ f 0`,
`∀ j, f j ≠ q`, and `2 ≤ M`. -/
def H1 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), 2 ≤ M → StrictMono f → (∀ j, (f j).Prime) →
    5 ≤ f 0 → (∀ j, f j ≠ q) →
    (∀ j, f (j + 1) + 1 = m j * f j) →
    (∀ j, ∃ a : ℕ, 1 ≤ a ∧ m j = 2 ^ a) →
    (∀ j, m j ≤ M) → (∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j + d) ≠ m j) →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ k : ℕ,
      let C := (1 + 3 ^ d) * (∏ i ∈ Finset.range k, m i)
      let F := C.primeFactors.erase 2
      (({3, q} : Finset ℕ) ∪ F).card ≤ B + W ∧
      (({3, q} : Finset ℕ) ∪ (F.filter fun r => r ^ 2 ∣ C)).card ≤ B) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
      let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬ c ∣ z + 1)).card ≤ W →
      A < n.factorization 2 → A < (n.primeFactors \ (Finset.range (k + 1)).image f).card →
      ∃ j ≤ k, f j ∉ P

/-- Multiplier chain with at least one odd prime divisor (`∃ j r, r.Prime ∧ r ≠ 2 ∧ r ∣ m j`),
with `5 ≤ f 0`, `∀ j, f j ≠ q`, `∀ j, 2 ∣ m j`, and `2 ≤ M`. -/
def H2 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), 2 ≤ M → StrictMono f → (∀ j, (f j).Prime) →
    5 ≤ f 0 → (∀ j, f j ≠ q) →
    (∀ j, f (j + 1) + 1 = m j * f j) →
    (∀ j, 2 ∣ m j) → (∃ j r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ m j) →
    (∀ j, m j ≤ M) → (∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j + d) ≠ m j) →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ k : ℕ,
      let C := (1 + 3 ^ d) * (∏ i ∈ Finset.range k, m i)
      let F := C.primeFactors.erase 2
      (({3, q} : Finset ℕ) ∪ F).card ≤ B + W ∧
      (({3, q} : Finset ℕ) ∪ (F.filter fun r => r ^ 2 ∣ C)).card ≤ B) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
      let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬ c ∣ z + 1)).card ≤ W →
      A < n.factorization 2 → A < (n.primeFactors \ (Finset.range (k + 1)).image f).card →
      ∃ j ≤ k, f j ∉ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2.H2 := by
  intro h1 h2 q B W f m M hmono hprime hrec hM haper hC
  by_cases hf2 : f 0 = 2
  · refine ⟨0, 0, fun n _ _ _ _ _ _ _ _ _ => ⟨0, le_rfl, ?_⟩⟩
    simp [hf2, Finset.mem_filter]
  · by_cases hf3 : f 0 = 3
    · refine ⟨0, 0, fun n _ h3S _ _ _ _ _ _ _ => ⟨0, le_rfl, ?_⟩⟩
      simp only [Finset.mem_filter] at h3S ⊢
      rw [hf3]
      intro h
      exact h3S.2.2 h.2.2
    · by_cases hfq : ∃ j, f j = q
      · obtain ⟨j0, hj0⟩ := hfq
        refine ⟨j0, 0, fun n _ _ hqS _ _ _ _ _ _ => ⟨j0, le_rfl, ?_⟩⟩
        simp only [Finset.mem_filter] at hqS ⊢
        rw [hj0]
        intro h
        exact hqS.2.2 h.2.2
      · push Not at hfq
        have hf0_ge5 : 5 ≤ f 0 := by
          have hp0 := hprime 0
          have hge2 := hp0.two_le
          have hne4 : f 0 ≠ 4 := fun h => by rw [h] at hp0; exact absurd hp0 (by decide)
          omega
        have hf5 : ∀ j, 5 ≤ f j := fun j => hf0_ge5.trans (hmono.monotone (Nat.zero_le j))
        have hm2 : ∀ j, 2 ∣ m j ∧ 2 ≤ m j := two_dvd_multiplier hf5 hprime hrec
        have hM2 : 2 ≤ M := (hm2 0).2.trans (hM 0)
        by_cases hodd : ∃ j r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ m j
        · exact h2 q B W f m M hM2 hmono hprime hf0_ge5 hfq hrec
            (fun j => (hm2 j).1) hodd hM haper hC
        · have hpow2 : ∀ j, ∃ a : ℕ, 1 ≤ a ∧ m j = 2 ^ a := by
            intro j
            rcases pow_two_or_odd_prime_dvd (hm2 j).2 with ha | ⟨r, hrp, hr2, hrd⟩
            · exact ha
            · exact absurd ⟨j, r, hrp, hr2, hrd⟩ hodd
          exact h1 q B W f m M hM2 hmono hprime hf0_ge5 hfq hrec hpow2 hM haper hC

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2_H2_R1
