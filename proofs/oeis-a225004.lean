import OMAStatements.S_oeis_a225004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a225004.main := by
  rintro n hn _ ⟨⟨⟨k, rfl⟩, hm, hcard⟩, _⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp at hm
  have hn0 : n ≠ 0 := by omega
  rw [sq]; refine Nat.mul_dvd_mul_left n ?_
  by_contra hkn
  rw [← Nat.factorization_prime_le_iff_dvd hk0 hn0, not_forall] at hkn
  obtain ⟨p, hp⟩ := hkn
  rw [Classical.not_imp, not_le] at hp
  set q := p ^ (n.factorization p + 1)
  have hpk : q ∣ k := (hp.1.pow_dvd_iff_le_factorization hk0).mpr hp.2
  have hpn : ¬ q ∣ n := by rw [hp.1.pow_dvd_iff_le_factorization hn0]; omega
  have hsub : n.divisors ∪ n.divisors.image (· * q) ⊆ (n * k).divisors := fun d hd => by
    rw [Finset.mem_union, Finset.mem_image] at hd; rw [Nat.mem_divisors]
    refine ⟨?_, mul_ne_zero hn0 hk0⟩
    rcases hd with hd | ⟨d', hd', rfl⟩
    · exact (Nat.dvd_of_mem_divisors hd).mul_right k
    · exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hd') hpk
  have hdisj : Disjoint n.divisors (n.divisors.image (· * q)) :=
    Finset.disjoint_left.2 fun d hd h2 => by
      obtain ⟨d', -, rfl⟩ := Finset.mem_image.1 h2
      exact hpn ((dvd_mul_left q d').trans (Nat.dvd_of_mem_divisors hd))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_right (pow_pos hp.1.pos _) h] at hc
  omega
