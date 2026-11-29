import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H4.R1.H1.R1.H2
-- Credit: @joaonevess
-- d=404: p=4126631533969610752526181761 | 2^404+1 -> q=2498798957 | p+1 -> 17 | q+1 and 17 | 2^404+1 (S4)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem prime_813402229 : Nat.Prime 813402229 := by
  refine lucas_primality 813402229 (6 : ZMod 813402229) ?_ (fun q hq hd => ?_)
  · rw [show 813402229 - 1 = 813402228 from by norm_num]
    reduce_mod_char
  · have e : 813402229 - 1 = [2 ^ 2, 3 ^ 1, 37 ^ 1, 1831987 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 2 = 406701114 from by norm_num]
      have h2 : (6 : ZMod 813402229) ^ 406701114 = ((813402228 : ℕ) : ZMod 813402229) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 3 = 271134076 from by norm_num]
      have h2 : (6 : ZMod 813402229) ^ 271134076 = ((317987723 : ℕ) : ZMod 813402229) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 37 = 21983844 from by norm_num]
      have h2 : (6 : ZMod 813402229) ^ 21983844 = ((795824218 : ℕ) : ZMod 813402229) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (813402229 - 1) / 1831987 = 444 from by norm_num]
      have h2 : (6 : ZMod 813402229) ^ 444 = ((653316649 : ℕ) : ZMod 813402229) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_2523228945996153559 : Nat.Prime 2523228945996153559 := by
  refine lucas_primality 2523228945996153559 (3 : ZMod 2523228945996153559) ?_ (fun q hq hd => ?_)
  · rw [show 2523228945996153559 - 1 = 2523228945996153558 from by norm_num]
    reduce_mod_char
  · have e : 2523228945996153559 - 1 = [2 ^ 1, 3 ^ 1, 43 ^ 1, 383 ^ 1, 31393 ^ 1, 813402229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 2 = 1261614472998076779 from by norm_num]
      have h2 : (3 : ZMod 2523228945996153559) ^ 1261614472998076779 = ((2523228945996153558 : ℕ) : ZMod 2523228945996153559) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 3 = 841076315332051186 from by norm_num]
      have h2 : (3 : ZMod 2523228945996153559) ^ 841076315332051186 = ((1974368488956435147 : ℕ) : ZMod 2523228945996153559) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 43 = 58679742930143106 from by norm_num]
      have h2 : (3 : ZMod 2523228945996153559) ^ 58679742930143106 = ((2085504406323798227 : ℕ) : ZMod 2523228945996153559) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 383 = 6588065133149226 from by norm_num]
      have h2 : (3 : ZMod 2523228945996153559) ^ 6588065133149226 = ((2363772513326694570 : ℕ) : ZMod 2523228945996153559) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 31393 = 80375527856406 from by norm_num]
      have h2 : (3 : ZMod 2523228945996153559) ^ 80375527856406 = ((332718099501055114 : ℕ) : ZMod 2523228945996153559) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_813402229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2523228945996153559 - 1) / 813402229 = 3102067902 from by norm_num]
      have h2 : (3 : ZMod 2523228945996153559) ^ 3102067902 = ((1688675102040712314 : ℕ) : ZMod 2523228945996153559) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 := by
  refine lucas_primality 4126631533969610752526181761 (3 : ZMod 4126631533969610752526181761) ?_ (fun q hq hd => ?_)
  · rw [show 4126631533969610752526181761 - 1 = 4126631533969610752526181760 from by norm_num]
    reduce_mod_char
  · have e : 4126631533969610752526181761 - 1 = [2 ^ 7, 5 ^ 1, 101 ^ 1, 25301 ^ 1, 2523228945996153559 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 2 = 2063315766984805376263090880 from by norm_num]
      have h2 : (3 : ZMod 4126631533969610752526181761) ^ 2063315766984805376263090880 = ((4126631533969610752526181760 : ℕ) : ZMod 4126631533969610752526181761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 5 = 825326306793922150505236352 from by norm_num]
      have h2 : (3 : ZMod 4126631533969610752526181761) ^ 825326306793922150505236352 = ((2247408024010062696730800689 : ℕ) : ZMod 4126631533969610752526181761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 101 = 40857737960095155965605760 from by norm_num]
      have h2 : (3 : ZMod 4126631533969610752526181761) ^ 40857737960095155965605760 = ((16777216 : ℕ) : ZMod 4126631533969610752526181761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 25301 = 163101519069191366053760 from by norm_num]
      have h2 : (3 : ZMod 4126631533969610752526181761) ^ 163101519069191366053760 = ((261023812150575871055972966 : ℕ) : ZMod 4126631533969610752526181761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2523228945996153559).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4126631533969610752526181761 - 1) / 2523228945996153559 = 1635456640 from by norm_num]
      have h2 : (3 : ZMod 4126631533969610752526181761) ^ 1635456640 = ((2924703268466806144327913459 : ℕ) : ZMod 4126631533969610752526181761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_2498798957 : Nat.Prime 2498798957 := by
  refine lucas_primality 2498798957 (2 : ZMod 2498798957) ?_ (fun q hq hd => ?_)
  · rw [show 2498798957 - 1 = 2498798956 from by norm_num]
    reduce_mod_char
  · have e : 2498798957 - 1 = [2 ^ 2, 41 ^ 1, 167 ^ 1, 91237 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2498798957 - 1) / 2 = 1249399478 from by norm_num]
      have h2 : (2 : ZMod 2498798957) ^ 1249399478 = ((2498798956 : ℕ) : ZMod 2498798957) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2498798957 - 1) / 41 = 60946316 from by norm_num]
      have h2 : (2 : ZMod 2498798957) ^ 60946316 = ((21747525 : ℕ) : ZMod 2498798957) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2498798957 - 1) / 167 = 14962868 from by norm_num]
      have h2 : (2 : ZMod 2498798957) ^ 14962868 = ((1927679484 : ℕ) : ZMod 2498798957) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2498798957 - 1) / 91237 = 27388 from by norm_num]
      have h2 : (2 : ZMod 2498798957) ^ 27388 = ((1762307592 : ℕ) : ZMod 2498798957) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem k_step {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 404 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, S6, _, _⟩ := facts hP hK E
  have hdiv_p : 4126631533969610752526181761 ∣ 2 ^ 404 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have hdiv_17 : 17 ∣ 2 ^ 404 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; reduce_mod_char
  have gp : 4126631533969610752526181761 ∈ P :=
    S2 4126631533969610752526181761 prime_4126631533969610752526181761 (by norm_num) (hnz (by norm_num)) (hdiv_p.trans hd)
  have gq : 2498798957 ∈ P :=
    S1 2498798957 prime_2498798957 (by norm_num) (hnz (by norm_num)) 4126631533969610752526181761 gp (by norm_num)
  exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (hdiv_17.trans hd) 2498798957 gq (by norm_num)

private theorem absurd_step {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hcls : padicValNat 2 n % 808 = 404) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 404) = 404 := by
    rw [ha]
    exact hcls
  exact k_step hP E (two_pow_add_one_dvd_of_odd_mul (d := 404) hD)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H4_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro _ _ _ _ _ _ hcls
  intros
  exact (OMA.Helpers.absurd_step h hiff hcls).elim
