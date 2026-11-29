import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2

private lemma pow_factorization_dvd_self {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) :
    p ^ n.factorization p ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn0]
  intro q
  rw [hp.factorization_pow, Finsupp.single_apply]
  split_ifs with hq
  · subst hq; exact le_rfl
  · exact Nat.zero_le _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2.H2 := by
  intro n hn S hS P a ha1 hodd
  have hpos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hpos.ne'
  have hdisj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    obtain ⟨hpr, _, hsq⟩ := (hS p).mp hpS
    have h2le := (mem_primeFactors_and_two_le_of_sq_dvd hn0 hpr hsq).2
    have h1 := (Finset.mem_filter.mp hpP).2.2
    omega
  have hunion : S ∪ P = n.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, P]
    constructor
    · rintro (hpS | ⟨hpf, hp2, -⟩)
      · obtain ⟨hpr, hp2, hsq⟩ := (hS p).mp hpS
        exact ⟨hp2, (mem_primeFactors_and_two_le_of_sq_dvd hn0 hpr hsq).1⟩
      · exact ⟨hp2, hpf⟩
    · rintro ⟨hp2, hpf⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have h1 : 1 ≤ n.factorization p :=
        (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
      by_cases hf1 : n.factorization p = 1
      · exact Or.inr ⟨hpf, hp2, hf1⟩
      · have h2 : 2 ≤ n.factorization p := by omega
        have hdvd : p ^ 2 ∣ n :=
          dvd_trans (Nat.pow_dvd_pow p h2) (pow_factorization_dvd_self hn0 hpr)
        exact Or.inl ((hS p).mpr ⟨hpr, hp2, hdvd⟩)
  have hpart : (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a := by
    have hP : ∏ p ∈ P, p = ∏ p ∈ P, p ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hP, ← Finset.prod_union hdisj, hunion]
    exact odd_part_eq_prod_erase_two hn0 ha1
  have hle : 2 ^ a + 1 ≤ (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    rw [hpart]
    have hdvd2a : 2 ^ a ∣ n := by
      dsimp only [a]
      rw [← Nat.factorization_def n Nat.prime_two]
      exact pow_factorization_dvd_self hn0 Nat.prime_two
    have hdiv_pos : 0 < n / 2 ^ a :=
      Nat.div_pos (Nat.le_of_dvd hpos hdvd2a) (by positivity)
    exact Nat.le_of_dvd hdiv_pos hodd
  exact ⟨hdisj, hunion, hpart, hle⟩
