import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1

/-!
# Reduction of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R1.H2

For every `q ∈ E` with `d q ∈ E` (where `d q = ordCompl[2] (1 + q)` and `E = S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)`):
1. Both `q` and `d q` are primes `≥ 95` (since `32 ∣ 1 + q`, `d q ≥ 3`, and `1 + q = 2 ^ v * d q`),
   so neither `q` nor `d q` is divisible by `3, 5, 13, 17`.
2. Hence `(2 ^ (v % 4) * d q) % 5 ≠ 1`, `(2 ^ (v % 8) * d q) % 17 ≠ 1`, and
   `(2 ^ (v % 12) * d q) % 13 ≠ 1`, where `v = (1 + q).factorization 2`.
3. Modulo `3`, `q % 3 = 1` ALWAYS holds! Moreover, splitting by the parity of `v`:
   - `H1` (`Even v`): forces `d q % 3 = 2`, hence `3 ∣ 1 + d q`, and since `d (d q) ∈ S` is prime
     and odd, **`d (d q) = 3`**!
   - `H2` (`Odd v`): forces `d q % 3 = 1` (alongside `q % 3 = 1`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1

open scoped BigOperators Classical

private lemma two_pow_mod_eq {v r m : ℕ} (hm1 : 1 < m) (hpow : 2 ^ r % m = 1) :
    2 ^ v % m = 2 ^ (v % r) % m := by
  have hdiv : v = r * (v / r) + v % r := (Nat.div_add_mod v r).symm
  have hmul : ∀ t : ℕ, 2 ^ (r * t) % m = 1 := by
    intro t
    induction t with
    | zero => exact Nat.mod_eq_of_lt hm1
    | succ t ih =>
      rw [mul_add, mul_one, pow_add, Nat.mul_mod, ih, hpow, one_mul]
      exact Nat.mod_eq_of_lt hm1
  conv_lhs => rw [hdiv, pow_add, Nat.mul_mod, hmul (v / r), one_mul, Nat.mod_mod]

private lemma not_mod_one_of_prime_gt {q d v r m : ℕ}
    (hq : q.Prime) (hm1 : 1 < m) (hm : m < q) (hpow : 2 ^ r % m = 1)
    (heq : 2 ^ v * d = 1 + q) :
    (2 ^ (v % r) * d) % m ≠ 1 := by
  intro h1
  have h2v : (2 ^ v * d) % m = 1 := by
    rw [Nat.mul_mod, two_pow_mod_eq hm1 hpow, ← Nat.mul_mod, h1]
  rw [heq] at h2v
  have hqm : q % m = 0 := by
    have hadd : (1 + q) % m = (1 + q % m) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hm1]
    rw [hadd] at h2v
    have hlt : q % m < m := Nat.mod_lt q (by omega)
    by_cases h0 : q % m = 0
    · exact h0
    · have : 1 + q % m < m ∨ 1 + q % m = m := by omega
      rcases this with hlt' | heq'
      · rw [Nat.mod_eq_of_lt hlt'] at h2v; omega
      · rw [heq', Nat.mod_self] at h2v; omega
  have hdvd : m ∣ q := Nat.dvd_of_mod_eq_zero hqm
  rcases hq.eq_one_or_self_of_dvd m hdvd with rfl | rfl <;> omega

private lemma mem_E_ge_95 {q : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hdS : ordCompl[2] (1 + q) ∈ S) (h32 : 32 ∣ 1 + q) :
    95 ≤ q ∧ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q := by
  have heq : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hv5 : 5 ≤ (1 + q).factorization 2 := by
    have h25 : 2 ^ 5 ∣ 1 + q := by simpa using h32
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h25
  have hpow32 : 32 ≤ 2 ^ (1 + q).factorization 2 := by
    calc 32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by decide) hv5
  have hd3 : 3 ≤ ordCompl[2] (1 + q) := (hS _ hdS).2
  have h96 : 96 ≤ 1 + q := by
    calc 96 = 32 * 3 := by decide
      _ ≤ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := Nat.mul_le_mul hpow32 hd3
      _ = 1 + q := heq
  exact ⟨by omega, heq⟩

/-- Even 2-adic valuation case: `Even ((1 + q).factorization 2)` forces `q % 3 = 1`, `d q % 3 = 2`,
and `d (d q) = 3`, alongside the mod 5, 13, 17 obstructions. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (E.filter (fun q => d q ∈ E ∧ Even ((1 + q).factorization 2) ∧
        95 ≤ q ∧ q % 3 = 1 ∧ d q % 3 = 2 ∧ d (d q) = 3 ∧
        ¬ 5 ∣ (1 + q).factorization 2 ∧
        (2 ^ ((1 + q).factorization 2 % 4) * d q) % 5 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * d q) % 17 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * d q) % 13 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1)).card ≤ K

/-- Odd 2-adic valuation case: `Odd ((1 + q).factorization 2)` forces `q % 3 = 1` and `d q % 3 = 1`,
alongside the mod 5, 13, 17 obstructions. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (E.filter (fun q => d q ∈ E ∧ Odd ((1 + q).factorization 2) ∧
        95 ≤ q ∧ q % 3 = 1 ∧ d q % 3 = 1 ∧
        ¬ 5 ∣ (1 + q).factorization 2 ∧
        (2 ^ ((1 + q).factorization 2 % 4) * d q) % 5 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * d q) % 17 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * d q) % 13 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 c hc hcsq
  obtain ⟨K₁, hK₁⟩ := h1 c hc hcsq
  obtain ⟨K₂, hK₂⟩ := h2 c hc hcsq
  refine ⟨K₁ + K₂, ?_⟩
  intro a S
  dsimp only
  intro ha5 hS4 hSI hSp hbal
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let d := fun q : ℕ => ordCompl[2] (1 + q)
  let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
  let F := E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2 ∧
    1 ≤ (1 + q).factorization 2 % 5 ∧ (1 + q).factorization 2 % 5 ≤ 4 ∧
    (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1)
  let F₁ := E.filter (fun q => d q ∈ E ∧ Even ((1 + q).factorization 2) ∧
    95 ≤ q ∧ q % 3 = 1 ∧ d q % 3 = 2 ∧ d (d q) = 3 ∧
    ¬ 5 ∣ (1 + q).factorization 2 ∧
    (2 ^ ((1 + q).factorization 2 % 4) * d q) % 5 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 8) * d q) % 17 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 12) * d q) % 13 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1)
  let F₂ := E.filter (fun q => d q ∈ E ∧ Odd ((1 + q).factorization 2) ∧
    95 ≤ q ∧ q % 3 = 1 ∧ d q % 3 = 1 ∧
    ¬ 5 ∣ (1 + q).factorization 2 ∧
    (2 ^ ((1 + q).factorization 2 % 4) * d q) % 5 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 8) * d q) % 17 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 12) * d q) % 13 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 5) * d q) % 31 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 3) * d q) % 7 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 10) * d q) % 11 ≠ 1)
  have hS3 : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨(hSp p hp).1, (Finset.mem_Icc.mp (hSI hp)).1⟩
  have hsub : F ⊆ F₁ ∪ F₂ := by
    intro q hqF
    simp only [F, Finset.mem_filter] at hqF
    rcases hqF with ⟨hqE, hdE, hnot5, _, _, h31, h7, h11⟩
    obtain ⟨hqS, hdS, h32q⟩ := Finset.mem_filter.mp hqE
    obtain ⟨_, hddS, h32d⟩ := Finset.mem_filter.mp hdE
    obtain ⟨hq95, heq_q⟩ := mem_E_ge_95 hS3 hdS h32q
    obtain ⟨hd95, heq_d⟩ := mem_E_ge_95 hS3 hddS h32d
    have hqp : q.Prime := (hS3 q hqS).1
    have hdp : (d q).Prime := (hS3 (d q) hdS).1
    have h5 := not_mod_one_of_prime_gt hqp (by decide : 1 < 5) (by omega) (by decide : 2 ^ 4 % 5 = 1) heq_q
    have h17 := not_mod_one_of_prime_gt hqp (by decide : 1 < 17) (by omega) (by decide : 2 ^ 8 % 17 = 1) heq_q
    have h13 := not_mod_one_of_prime_gt hqp (by decide : 1 < 13) (by omega) (by decide : 2 ^ 12 % 13 = 1) heq_q
    have hmod3_ne : (2 ^ ((1 + q).factorization 2 % 2) * d q) % 3 ≠ 1 :=
      not_mod_one_of_prime_gt hqp (by decide : 1 < 3) (by omega) (by decide : 2 ^ 2 % 3 = 1) heq_q
    have hdp_ne3 : d q % 3 ≠ 0 := by
      intro h0
      have hd3 : 3 ∣ d q := Nat.dvd_of_mod_eq_zero h0
      rcases hdp.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
    have hqp_ne3 : q % 3 ≠ 0 := by
      intro h0
      have hq3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      rcases hqp.eq_one_or_self_of_dvd 3 hq3 with h | h <;> omega
    rw [Finset.mem_union]
    rcases Nat.even_or_odd ((1 + q).factorization 2) with heven | hodd
    · left
      have hv2 : (1 + q).factorization 2 % 2 = 0 := by obtain ⟨k, hk⟩ := heven; omega
      have hd3 : d q % 3 = 2 := by
        rw [hv2, pow_zero, one_mul] at hmod3_ne
        omega
      have hq3 : q % 3 = 1 := by
        have h1q : (1 + q) % 3 = 2 := by
          rw [← heq_q, Nat.mul_mod, two_pow_mod_eq (by decide : 1 < 3) (by decide : 2 ^ 2 % 3 = 1),
            hv2, hd3]
          decide
        omega
      have hdd3 : d (d q) = 3 := by
        have h3dvd : 3 ∣ 1 + d q := Nat.dvd_of_mod_eq_zero (by omega)
        rw [← heq_d] at h3dvd
        have hcop : Nat.Coprime 3 (2 ^ (1 + d q).factorization 2) :=
          (by decide : Nat.Coprime 3 2).pow_right _
        have h3dd : 3 ∣ d (d q) := hcop.dvd_of_dvd_mul_left h3dvd
        have hddp : (d (d q)).Prime := (hS3 _ hddS).1
        exact ((Nat.prime_dvd_prime_iff_eq (by decide) hddp).mp h3dd).symm
      simp only [F₁, Finset.mem_filter]
      exact ⟨hqE, hdE, heven, hq95, hq3, hd3, hdd3, hnot5, h5, h17, h13, h31, h7, h11⟩
    · right
      have hv2 : (1 + q).factorization 2 % 2 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
      have hd3 : d q % 3 = 1 := by
        rw [hv2, pow_one, Nat.mul_mod] at hmod3_ne
        omega
      have hq3 : q % 3 = 1 := by
        have h1q : (1 + q) % 3 = 2 := by
          rw [← heq_q, Nat.mul_mod, two_pow_mod_eq (by decide : 1 < 3) (by decide : 2 ^ 2 % 3 = 1),
            hv2, hd3]
          decide
        omega
      simp only [F₂, Finset.mem_filter]
      exact ⟨hqE, hdE, hodd, hq95, hq3, hd3, hnot5, h5, h17, h13, h31, h7, h11⟩
  have hcard : F.card ≤ F₁.card + F₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le F₁ F₂)
  have hF₁ : F₁.card ≤ K₁ := by convert hK₁ a S ha5 hS4 hSI hSp hbal
  have hF₂ : F₂.card ≤ K₂ := by convert hK₂ a S ha5 hS4 hSI hSp hbal
  exact (by convert hcard : _ ≤ F₁.card + F₂.card).trans (Nat.add_le_add hF₁ hF₂)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R1_H2_R1
