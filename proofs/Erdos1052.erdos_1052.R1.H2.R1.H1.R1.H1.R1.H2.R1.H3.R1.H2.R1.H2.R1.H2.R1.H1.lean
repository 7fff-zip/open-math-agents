import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @joaonevess
-- The class is empty, so A = 0 suffices: since padicValNat 2 n % 1048 = 524,
-- 2^524 + 1 divides 2^(padicValNat 2 n) + 1. The 16-digit prime p = 1271332666556177
-- divides 2^524 + 1, forcing p into the simple odd prime set P. Then 499 divides p + 1,
-- forcing 499 into P, and 5^2 = 25 divides 499 + 1 = 500, contradicting S6.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private theorem prime_85962563 : Nat.Prime 85962563 := by
  refine lucas_primality 85962563 (2 : ZMod 85962563) ?_ (fun q hq hd => ?_)
  · rw [show 85962563 - 1 = 85962562 from by norm_num]
    reduce_mod_char
  · have e : 85962563 - 1 = [2 ^ 1, 7 ^ 2, 877169 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85962563 - 1) / 2 = 42981281 from by norm_num]
      have h2 : (2 : ZMod 85962563) ^ 42981281 = ((85962562 : ℕ) : ZMod 85962563) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85962563 - 1) / 7 = 12280366 from by norm_num]
      have h2 : (2 : ZMod 85962563) ^ 12280366 = ((49183690 : ℕ) : ZMod 85962563) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (85962563 - 1) / 877169 = 98 from by norm_num]
      have h2 : (2 : ZMod 85962563) ^ 98 = ((19925220 : ℕ) : ZMod 85962563) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_3094652269 : Nat.Prime 3094652269 := by
  refine lucas_primality 3094652269 (2 : ZMod 3094652269) ?_ (fun q hq hd => ?_)
  · rw [show 3094652269 - 1 = 3094652268 from by norm_num]
    reduce_mod_char
  · have e : 3094652269 - 1 = [2 ^ 2, 3 ^ 2, 85962563 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3094652269 - 1) / 2 = 1547326134 from by norm_num]
      have h2 : (2 : ZMod 3094652269) ^ 1547326134 = ((3094652268 : ℕ) : ZMod 3094652269) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3094652269 - 1) / 3 = 1031550756 from by norm_num]
      have h2 : (2 : ZMod 3094652269) ^ 1031550756 = ((48032510 : ℕ) : ZMod 3094652269) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_85962563).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3094652269 - 1) / 85962563 = 36 from by norm_num]
      have h2 : (2 : ZMod 3094652269) ^ 36 = ((637126818 : ℕ) : ZMod 3094652269) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_86650263533 : Nat.Prime 86650263533 := by
  refine lucas_primality 86650263533 (2 : ZMod 86650263533) ?_ (fun q hq hd => ?_)
  · rw [show 86650263533 - 1 = 86650263532 from by norm_num]
    reduce_mod_char
  · have e : 86650263533 - 1 = [2 ^ 2, 7 ^ 1, 3094652269 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86650263533 - 1) / 2 = 43325131766 from by norm_num]
      have h2 : (2 : ZMod 86650263533) ^ 43325131766 = ((86650263532 : ℕ) : ZMod 86650263533) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86650263533 - 1) / 7 = 12378609076 from by norm_num]
      have h2 : (2 : ZMod 86650263533) ^ 12378609076 = ((69570537765 : ℕ) : ZMod 86650263533) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3094652269).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (86650263533 - 1) / 3094652269 = 28 from by norm_num]
      have h2 : (2 : ZMod 86650263533) ^ 28 = ((268435456 : ℕ) : ZMod 86650263533) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem prime_1271332666556177 : Nat.Prime 1271332666556177 := by
  refine lucas_primality 1271332666556177 (3 : ZMod 1271332666556177) ?_ (fun q hq hd => ?_)
  · rw [show 1271332666556177 - 1 = 1271332666556176 from by norm_num]
    reduce_mod_char
  · have e : 1271332666556177 - 1 = [2 ^ 4, 7 ^ 1, 131 ^ 1, 86650263533 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1271332666556177 - 1) / 2 = 635666333278088 from by norm_num]
      have h2 : (3 : ZMod 1271332666556177) ^ 635666333278088 =
          ((1271332666556176 : ℕ) : ZMod 1271332666556177) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1271332666556177 - 1) / 7 = 181618952365168 from by norm_num]
      have h2 : (3 : ZMod 1271332666556177) ^ 181618952365168 =
          ((502195588349895 : ℕ) : ZMod 1271332666556177) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1271332666556177 - 1) / 131 = 9704829515696 from by norm_num]
      have h2 : (3 : ZMod 1271332666556177) ^ 9704829515696 =
          ((1271332665507601 : ℕ) : ZMod 1271332666556177) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_86650263533).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1271332666556177 - 1) / 86650263533 = 14672 from by norm_num]
      have h2 : (3 : ZMod 1271332666556177) ^ 14672 =
          ((1039343677017114 : ℕ) : ZMod 1271332666556177) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private theorem k_d524 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 524 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hdiv : 1271332666556177 ∣ 2 ^ 524 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    reduce_mod_char
  have gp : 1271332666556177 ∈ P :=
    S2 1271332666556177 prime_1271332666556177 (by norm_num) (hnz (by norm_num)) (hdiv.trans hd)
  have g499 : 499 ∈ P :=
    S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 1271332666556177 gp (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)

private theorem absurd_d524 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hcls : padicValNat 2 n % 1048 = 524) : False := by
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
  have hD : n.factorization 2 % (2 * 524) = 524 := by
    rw [ha]
    exact hcls
  exact k_d524 hP E (two_pow_add_one_dvd_of_odd_mul (d := 524) hD)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro _ _ _ _ hcls
  intros
  exact (OMA.Helpers.absurd_d524 h hiff hcls).elim
