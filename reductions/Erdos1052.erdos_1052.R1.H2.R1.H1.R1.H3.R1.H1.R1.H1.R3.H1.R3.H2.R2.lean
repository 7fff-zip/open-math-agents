import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2
-- Credit: @jannces
-- Idea: by the unitary product formula, v2(n)+1 is the sum over odd p of v2(p^e+1).
-- Each counted r gives its own simple prime t with 8 | t+1 (r is the odd part of t+1),
-- so 2*count + omega_odd <= v2(n)+1. So the count is bounded once the 2-adic excess
-- v2(n) - omega_odd is bounded in terms of q (H2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R2

/-- Unitary product formula for unitary perfect numbers: sigma*(n) = 2n. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n

/-- The 2-adic excess v2(n) - omega_odd(n) is bounded in terms of q in this regime. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2*q + 1 < n.factorization 2 + 1 →
    n.factorization 2 ≤ (n.primeFactors.erase 2).card + B

lemma odd_part_eq {r r' a a' k k' : ℕ} (hr : r.Prime) (hr' : r'.Prime) (h3 : 3 < r)
    (h : 4^(k+1)*(2^a*r) = 4^(k'+1)*(2^a'*r')) : r = r' := by
  have ho : Odd r := hr.odd_of_ne_two (by omega)
  have e2 : 4^(k'+1)*(2^a'*r') = 2^(2*(k'+1)+a') * r' := by
    rw [pow_add 2 (2*(k'+1)) a', pow_mul, show (2:ℕ)^2 = 4 by norm_num]; ring
  rw [e2] at h
  have hc : Nat.Coprime r (2^(2*(k'+1)+a')) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_two_left.mpr ho).symm)
  have hd : r ∣ r' := by
    have : r ∣ 2^(2*(k'+1)+a') * r' := h ▸ (dvd_mul_left r _).mul_left _
    exact hc.dvd_of_dvd_mul_left this
  exact (Nat.prime_dvd_prime_iff_eq hr hr').mp hd

lemma v2_odd_ge (p v : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    1 ≤ (p ^ v + 1).factorization 2 := by
  have ho : Odd p := hp.odd_of_ne_two h2
  have : 2 ∣ p ^ v + 1 := by
    rw [← even_iff_two_dvd]; exact (ho.pow).add_one
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by positivity)).mp this

lemma v2_ge3 (t : ℕ) (h : 8 ∣ t + 1) : 3 ≤ (t + 1).factorization 2 := by
  have : 2 ^ 3 ∣ t + 1 := by simpa using h
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp this

lemma v2_sum (n : ℕ) (hn : n ≠ 0) (hm : 1 ≤ n.factorization 2)
    (hprod : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n) :
    n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1).factorization 2 := by
  have h1 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn]
    simp [Nat.Prime.factorization_self Nat.prime_two]; ring
  rw [← h1, ← hprod, Nat.factorization_prod (fun x _ => by positivity), Finsupp.finsetSum_apply]
  symm
  apply Finset.sum_erase
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [← even_iff_two_dvd, Nat.even_add_one, not_not, Nat.even_pow]
  exact ⟨even_two, by omega⟩

lemma count_sum (n : ℕ) :
    (n.primeFactors.erase 2).card + 2 * ((n.primeFactors.erase 2).filter
      (fun t => n.factorization t = 1 ∧ 8 ∣ t + 1)).card ≤
    ∑ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1).factorization 2 := by
  classical
  set E := n.primeFactors.erase 2
  have key : ∀ p ∈ E, (1 + 2 * (if (n.factorization p = 1 ∧ 8 ∣ p + 1) then 1 else 0)) ≤
      (p ^ n.factorization p + 1).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    split_ifs with h
    · rw [h.1, pow_one]; have := v2_ge3 p h.2; omega
    · have := v2_odd_ge p (n.factorization p) hpp hp2; omega
  calc E.card + 2 * (E.filter (fun t => n.factorization t = 1 ∧ 8 ∣ t + 1)).card
      = ∑ p ∈ E, (1 + 2 * (if (n.factorization p = 1 ∧ 8 ∣ p + 1) then 1 else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]; simp
    _ ≤ _ := Finset.sum_le_sum key

open Classical in
lemma card_R_le (n : ℕ) :
    (n.primeFactors.filter (fun r => 3 < r ∧ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)))).card ≤
    ((n.primeFactors.erase 2).filter (fun t => n.factorization t = 1 ∧ 8 ∣ t + 1)).card := by
  apply Finset.card_le_card_of_forall_subsingleton
    (fun r t => r.Prime ∧ 3 < r ∧ ∃ a k : ℕ, t + 1 = 4^(k+1)*(2^a*r))
  · intro r hr
    simp only [Finset.mem_filter] at hr
    obtain ⟨hrP, h3, s, hs, t, ht, hst, _, ht1, h8, a, k, hsa, htk⟩ := hr
    refine ⟨t, ?_, Nat.prime_of_mem_primeFactors hrP, h3, a, k, by rw [htk, hsa]⟩
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨⟨?_, ht⟩, ht1, h8⟩
    rintro rfl; omega
  · intro t _ r1 hr1 r2 hr2
    obtain ⟨_, ⟨hp1, h31, a1, k1, e1⟩⟩ := hr1
    obtain ⟨_, ⟨hp2, h32, a2, k2, e2⟩⟩ := hr2
    exact odd_part_eq hp1 hp2 h31 (e1 ▸ e2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3.H2 := by
  intro h1 h2 q
  obtain ⟨B, hB⟩ := h2 q
  refine ⟨B, ?_⟩
  intro n hn S hS h3 hq hq3 hd hbud
  have hex := hB n hn S hS h3 hq hq3 hd hbud
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn.2
  have hsum := v2_sum n hn0 (by omega) (h1 n hn)
  have hc := count_sum n
  have hR := card_R_le n
  have hT : ((n.primeFactors.erase 2).filter (fun t => n.factorization t = 1 ∧ 8 ∣ t + 1)).card ≤ B := by
    omega
  exact le_trans hR hT

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R2
