import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3
import Mathlib

namespace OMA.Fable

theorem two_pow_even_mod3 (k : ℕ) : 2 ^ (k + k) % 3 = 1 := by
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

theorem two_pow_odd_mod3 (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem mod3_facts (p e : ℕ) : (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  constructor
  · rintro ⟨hp, k, rfl⟩
    have h : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp]
      exact two_pow_odd_mod3 k
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · have h : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]
        norm_num
      omega
    · have h : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp]
        exact two_pow_even_mod3 k
      omega

theorem three_count (P : Finset ℕ) (e : ℕ → ℕ) [DecidablePred fun p => p % 3 = 2 ∧ Odd (e p)] :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  have h1 : ∏ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    rw [Finset.mem_filter] at hp
    exact (mod3_facts p (e p)).1 hp.2
  have h2 : ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) ∣
      ∏ p ∈ P, (1 + p ^ e p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rw [Finset.prod_const] at h1
  have hne : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp (h1.trans h2)

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H1 := by
  intro P e
  exact OMA.Fable.three_count P e
