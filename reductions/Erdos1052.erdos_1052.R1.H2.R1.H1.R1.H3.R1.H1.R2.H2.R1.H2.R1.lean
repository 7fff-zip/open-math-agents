import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1

/-!
# Excess valuations from unitary divisor components

Separate the contributions from the binary component, odd primes of exponent one,
and higher odd prime powers. For the binary and higher-power components, use
Fermat's little theorem and lifting the exponent to express the excess valuation
with a fixed exponent that depends only on the receiving prime.
-/

-- Credit: @sn31122

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1

open Finset

/-- For a shift with exponent coprime to the receiver prime, the positive valuation
is the valuation in Fermat's little theorem for the same base and prime. -/
private lemma fermat_valuation {p q m : ℕ} (hp : 1 < p) (hq : q.Prime)
    (hq2 : q ≠ 2) (hm : m ≠ 0) (hqm : ¬ q ∣ m) (h : q ∣ 1 + p ^ m) :
    (1 + p ^ m).factorization q = (p ^ (q - 1) - 1).factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  have hodd := hq.odd_of_ne_two hq2
  have hd : q ∣ p ^ m + 1 := by simpa only [Nat.add_comm] using h
  have hqp : ¬ q ∣ p ^ m := fun hdvd => hq.not_dvd_one ((Nat.dvd_add_right hdvd).mp hd)
  have hbase : ¬ q ∣ p := fun hdiv => hqp (dvd_pow hdiv hm)
  have hpow : 1 < p ^ m := by simpa using Nat.pow_lt_pow_left hp hm
  have hsub : ¬ q ∣ p ^ m - 1 := by
    intro hdvd
    have htwo : q ∣ 2 := by
      convert Nat.dvd_sub hd hdvd using 1
      omega
    have hle := Nat.le_of_dvd (show 0 < (2 : ℕ) by decide) htwo
    exact hq2 (le_antisymm hle hq.two_le)
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  have hkpos : k ≠ 0 := by
    have := hq.two_le
    omega
  have hqk : ¬ q ∣ k := by
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hkpos) hdvd
    omega
  have hexp : q - 1 = 2 * k := by omega
  have hsq : (p ^ m) ^ 2 - 1 = (p ^ m + 1) * (p ^ m - 1) := by
    simpa using Nat.pow_two_sub_pow_two (p ^ m) 1
  have hleft := padicValNat.pow_sub_pow hodd
    (show 1 < (p ^ m) ^ 2 by simpa using Nat.pow_lt_pow_left hpow (by decide : 2 ≠ 0))
    (by rw [hsq]; exact dvd_mul_of_dvd_left hd _)
    (fun hdvd => hqp (hq.dvd_of_dvd_pow hdvd)) hkpos
  rw [← pow_mul, ← hexp, one_pow, hsq,
    padicValNat.mul (by omega : p ^ m + 1 ≠ 0) (Nat.sub_ne_zero_of_lt hpow),
    padicValNat.eq_zero_of_not_dvd hsub, padicValNat.eq_zero_of_not_dvd hqk,
    add_zero, add_zero] at hleft
  have hqexp : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hfermat : q ∣ p ^ (q - 1) - 1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hq
      (hq.coprime_iff_not_dvd.mpr hbase).symm)
  have hright := padicValNat.pow_sub_pow hodd
    (show 1 < p ^ (q - 1) by simpa using Nat.pow_lt_pow_left hp hqexp)
    hfermat (fun hdvd => hbase (hq.dvd_of_dvd_pow hdvd)) hm
  rw [← pow_mul, Nat.mul_comm (q - 1) m, pow_mul, one_pow,
    padicValNat.eq_zero_of_not_dvd hqm, add_zero] at hright
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, Nat.add_comm 1]
  exact hleft.symm.trans hright

/-- The base-2 contribution to excess valuation, expressed by the Fermat residue of 2. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    (∑ q ∈ Q.filter (fun q => 2 ∈ n.primeFactors ∧
      q ∣ 1 + 2 ^ (ordCompl[q] (n.factorization 2))),
      ((2 ^ (q - 1) - 1).factorization q - 1)) ≤ K

/-- Contributions from simple odd sources. Their shift is always p + 1. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    (∑ q ∈ Q, ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      ((1 + p).factorization q - 1)) ≤ K

/-- Contributions from repeated odd sources, using each base's Fermat residue. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    (∑ q ∈ Q, ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧
      q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))),
      ((p ^ (q - 1) - 1).factorization q - 1)) ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1.H2 := by
  intro binary simple repeated B
  obtain ⟨Kb, hb⟩ := binary B
  obtain ⟨Ks, hs⟩ := simple B
  obtain ⟨Kr, hr⟩ := repeated B
  refine ⟨Kb + Ks + Kr, ?_⟩
  intro n hn h9 hother hB
  let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
  let incident (q p : ℕ) := q ∣ 1 + p ^ (ordCompl[q] (n.factorization p))
  let excess (q p : ℕ) := (1 + p ^ (ordCompl[q] (n.factorization p))).factorization q - 1
  let binaryTerm (q : ℕ) := if 2 ∈ n.primeFactors ∧ incident q 2
      then (2 ^ (q - 1) - 1).factorization q - 1 else 0
  let simpleTerm (q : ℕ) := ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
    ((1 + p).factorization q - 1)
  let repeatedTerm (q : ℕ) := ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧
    2 ≤ n.factorization p ∧ incident q p), ((p ^ (q - 1) - 1).factorization q - 1)
  have normalized {q p : ℕ} (hq : q ∈ Q) (hp : p ∈ n.primeFactors) (hi : incident q p) :
      excess q p = (p ^ (q - 1) - 1).factorization q - 1 := by
    obtain ⟨hqmem, hq2, _⟩ := Finset.mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hqmem
    have he := Nat.prime_of_mem_primeFactors hp
    have hex : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    exact congrArg (fun v : ℕ => v - 1) (fermat_valuation he.one_lt hprime hq2
      (Nat.ordCompl_pos q hex).ne' (Nat.not_dvd_ordCompl hprime hex) hi)
  have splitSources (q : ℕ) (hq : q ∈ Q) :
      (∑ p ∈ n.primeFactors.filter (incident q), excess q p) =
        binaryTerm q + simpleTerm q + repeatedTerm q := by
    let S := n.primeFactors.filter (incident q)
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p = 2) (excess q)
    have hsplit' := Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => p ≠ 2)) (fun p => n.factorization p = 1) (excess q)
    have hbinary : (∑ p ∈ S.filter (fun p => p = 2), excess q p) = binaryTerm q := by
      classical
      by_cases h : 2 ∈ S
      · have hset : S.filter (fun p => p = 2) = {2} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun hp => hp.2, fun hp => ⟨hp.symm ▸ h, hp⟩⟩
        have hmem := Finset.mem_filter.mp h
        have he := normalized hq hmem.1 hmem.2
        simp [hset, binaryTerm, hmem.1, hmem.2, he]
      · have hset : S.filter (fun p => p = 2) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hp
          exact h hp
        have hh : ¬ (2 ∈ n.primeFactors ∧ incident q 2) := by simpa [S] using h
        simp only [hset, Finset.sum_empty, binaryTerm, if_neg hh]
    have hsimple :
        (∑ p ∈ (S.filter (fun p => p ≠ 2)).filter (fun p => n.factorization p = 1),
          excess q p) = simpleTerm q := by
      let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      have hset :
          (S.filter (fun p => p ≠ 2)).filter (fun p => n.factorization p = 1) =
            T.filter (incident q) := by
        ext p
        simp only [S, T, Finset.mem_filter]
        tauto
      rw [hset, Finset.sum_filter]
      change (∑ p ∈ T, if incident q p then excess q p else 0) =
        ∑ p ∈ T, ((1 + p).factorization q - 1)
      apply Finset.sum_congr rfl
      intro p hp
      have he := (Finset.mem_filter.mp hp).2.2
      have hone : ordCompl[q] (n.factorization p) = 1 := by simp [he]
      by_cases hi : incident q p
      · simp [hi, excess, hone]
      · have hnot : ¬ q ∣ 1 + p := by simpa [incident, hone] using hi
        simp [hi, Nat.factorization_eq_zero_of_not_dvd hnot]
    have hrepeated :
        (∑ p ∈ (S.filter (fun p => p ≠ 2)).filter (fun p => n.factorization p ≠ 1),
          excess q p) = repeatedTerm q := by
      have hset :
          (S.filter (fun p => p ≠ 2)).filter (fun p => n.factorization p ≠ 1) =
            n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ incident q p) := by
        ext p
        simp only [S, Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨hmem, hi⟩, hne⟩, he⟩
          have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
          exact ⟨hmem, hne, by omega, hi⟩
        · rintro ⟨hmem, hne, he, hi⟩
          exact ⟨⟨⟨hmem, hi⟩, hne⟩, by omega⟩
      rw [hset]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hmem, _, _, hi⟩ := Finset.mem_filter.mp hp
      exact normalized hq hmem hi
    change (∑ p ∈ S, excess q p) = _
    rw [← hsplit, ← hsplit', hbinary, hsimple, hrepeated, add_assoc]
  have hbinary : (∑ q ∈ Q, binaryTerm q) ≤ Kb := by
    simpa only [Finset.sum_filter, Q, binaryTerm, incident] using hb n hn h9 hother hB
  have hsimple : (∑ q ∈ Q, simpleTerm q) ≤ Ks := hs n hn h9 hother hB
  have hrepeated : (∑ q ∈ Q, repeatedTerm q) ≤ Kr := hr n hn h9 hother hB
  change (∑ q ∈ Q, ∑ p ∈ n.primeFactors.filter (incident q), excess q p) ≤ _
  rw [Finset.sum_congr rfl splitSources, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add hbinary hsimple) hrepeated

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1
