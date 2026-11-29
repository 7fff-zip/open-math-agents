import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R3.H1
-- Credit: @jannces

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H1_R1

-- The unitary divisor sum is multiplicative: sigma star of n is the product of 1 + p ^ v_p(n).
def H1 : Prop := ∀ n : ℕ, 0 < n →
    (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)

-- The 2-adic valuation of n is uniformly bounded on this branch.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

-- 2-adic budget: every odd prime of n contributes a factor 2 to sigma star of n = 2n,
-- and every prime above 3 of 1 + p ^ v_p(n) is a prime of n.
lemma key (hS : H1) (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (p : ℕ) (hp : p ∈ n.primeFactors) :
    ((1 + p ^ n.factorization p).primeFactors.filter (fun q => 3 < q)).card ≤ padicValNat 2 n + 2 := by
  have hn0 : 0 < n := hn.2
  have hprod : 2 * n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← hS n hn0, hn.1]; ring
  have h1 : (1 + p ^ n.factorization p).primeFactors.filter (fun q => 3 < q) ⊆ n.primeFactors := by
    intro q hq
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain ⟨⟨hqp, hqd, -⟩, hq3⟩ := hq
    have : q ∣ 2 * n := hprod ▸ hqd.trans (Finset.dvd_prod_of_mem _ hp)
    have hq2 : q ∣ n := by
      rcases (Nat.Prime.dvd_mul hqp).1 this with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · exact h
    exact Nat.mem_primeFactors.2 ⟨hqp, hq2, hn0.ne'⟩
  have h2 : n.primeFactors.card ≤ (n.primeFactors.filter (fun x => x ≠ 2)).card + 1 := by
    have := Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun x => x ≠ 2)
    have h3 : (n.primeFactors.filter (fun x => ¬ x ≠ 2)).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      simp at ha hb; omega
    omega
  have h4 : 2 ^ (n.primeFactors.filter (fun x => x ≠ 2)).card ∣ 2 * n := by
    rw [hprod]
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p)
      (Finset.filter_subset (fun x => x ≠ 2) n.primeFactors))
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain ⟨⟨hqp, -, -⟩, hq2⟩ := hq
    have hodd : Odd q := hqp.odd_of_ne_two hq2
    have : Odd (q ^ n.factorization q) := hodd.pow
    obtain ⟨k, hk⟩ := this
    exact ⟨k + 1, by omega⟩
  have h5 : (n.primeFactors.filter (fun x => x ≠ 2)).card ≤ padicValNat 2 n + 1 := by
    have h6 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 h4
    rw [Nat.factorization_mul (by norm_num) hn0.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at h6
    rw [Nat.factorization_def n Nat.prime_two] at h6
    omega
  have := Finset.card_le_card h1
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3.H1 := by
  intro hS hA
  obtain ⟨A, hA⟩ := hA
  refine ⟨A + 2, ?_⟩
  intro n hn hodd h5 h800 hd1 hd2 p hp
  have := key hS n hn p hp
  have := hA n hn hodd h5 h800 hd1 hd2
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H1_R1
