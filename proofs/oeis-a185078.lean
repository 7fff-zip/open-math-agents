import OMAStatements.S_oeis_a185078
import Mathlib

open OMA.S_oeis_a185078

namespace A185078D

lemma cnt0 (N : ℕ) : ((Finset.range (2 * N)).filter (fun m => ¬ 2 ∣ m)).card = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [e, Finset.range_add_one, Finset.filter_insert,
      if_pos (show ¬ 2 ∣ 2 * N + 1 by omega), Finset.card_insert_of_notMem (by simp),
      Finset.range_add_one, Finset.filter_insert,
      if_neg (show ¬ ¬ 2 ∣ 2 * N by omega), ih]

lemma cnt (N : ℕ) : ((Finset.Ico 1 (2 * N)).filter (fun m => ¬ 2 ∣ m)).card = N := by
  have h : (Finset.Ico 1 (2 * N)).filter (fun m => ¬ 2 ∣ m) =
      (Finset.range (2 * N)).filter (fun m => ¬ 2 ∣ m) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    omega
  rw [h, cnt0]

lemma iphi_gen (e : ℕ) (he0 : e ≠ 0) (hmask : ∀ v, v < e → (v &&& e = 0 ↔ v = 0)) :
    iphi (2 ^ e) = ((Finset.Ico 1 (2 ^ e)).filter (fun m => ¬ 2 ∣ m)).card := by
  have hfac : (2 ^ e).factorization 2 = e := by
    rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
  unfold iphi
  congr 1
  apply Finset.filter_congr
  intro m hm
  rw [Finset.mem_Ico] at hm
  have hv : m.factorization 2 < e := by
    have h1 : 2 ^ m.factorization 2 ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m 2)
    have h2 : 2 ^ m.factorization 2 < 2 ^ e := lt_of_le_of_lt h1 hm.2
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  simp only [InfCoprime, Nat.primeFactors_prime_pow he0 Nat.prime_two, Finset.mem_singleton,
    forall_eq, hfac]
  rw [hmask _ hv, Nat.factorization_eq_zero_iff]
  constructor
  · rintro (h | h | h)
    · exact absurd Nat.prime_two h
    · exact h
    · omega
  · intro h; exact Or.inr (Or.inl h)

lemma two_le (j : ℕ) : 2 ≤ 2 ^ (j + 1) := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma iphi_eq (j : ℕ) : 2 * iphi (2 ^ (2 ^ (j + 1) - 1)) = 2 ^ (2 ^ (j + 1) - 1) := by
  have hj := two_le j
  rw [iphi_gen _ (by omega)]
  · have h2 : 2 ^ (2 ^ (j + 1) - 1) = 2 * 2 ^ (2 ^ (j + 1) - 2) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2, cnt]
  · intro v hv
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

end A185078D

theorem OMA.solution : type_of% @OMA.S_oeis_a185078.main := by
  have hinj : Function.Injective (fun j : ℕ => 2 ^ (2 ^ (j + 1) - 1)) := by
    intro a b hab
    have h1 := Nat.pow_right_injective (le_refl 2) hab
    have ha := A185078D.two_le a
    have hb := A185078D.two_le b
    have h2 : 2 ^ (a + 1) = 2 ^ (b + 1) := by omega
    have := Nat.pow_right_injective (le_refl 2) h2
    omega
  refine Set.infinite_of_injective_forall_mem hinj ?_
  intro j
  have hj := A185078D.two_le j
  refine ⟨?_, A185078D.iphi_eq j⟩
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
