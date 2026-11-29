import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R2.H1.R1
Credit: @ALavault
Splits the 64 | padicValNat 2 n branch modulo 128 into:
  H1: 128 | padicValNat 2 n (upgrading 64 <= a to 128 <= a) with certified prime-pair floor 25111 <= z,
  H2: padicValNat 2 n % 128 = 64 with both F_6 factors 274177 and 67280421310721 in S,
      Even (n.factorization 67280421310721), and pair-budget floor 27509 <= z,
  H3: padicValNat 2 n % 128 = 64 with 274177 simple (274177 | n, not 274177^2 | n),
      forced successor 137089 in S (via 5 | 137090 colliding with 19), 67280421310721 in S,
      Even (n.factorization 67280421310721), and pair-budget floor 30578 <= z.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

private lemma odd_mult {c m : ℕ} (hm : Odd m) : 2 ^ c + 1 ∣ 2 ^ (c * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ c) 1 hm
  rwa [one_pow, ← pow_mul] at h

private lemma zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

private theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 =
          ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 =
          ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 =
          ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 =
          ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 =
          ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private lemma z_floor_cert (j : ℕ) (hj : j < 18) :
    ¬ (Nat.Prime (25003 + 6 * j) ∧ Nat.Prime (50005 + 12 * j)) := by
  interval_cases j <;> norm_num

private lemma z_ge_25111 {z q : ℕ} (hz25 : 25000 ≤ z) (hz3 : z % 3 = 1)
    (hzp : z.Prime) (hqp : q.Prime) (hlink : q + 1 = 2 * z) : 25111 ≤ z := by
  by_contra hlt
  have hz2 : z ≠ 2 := by omega
  have hzodd : z % 2 = 1 := hzp.eq_two_or_odd.resolve_left hz2
  have hj : (z - 25003) / 6 < 18 := by omega
  have hz_eq : 25003 + 6 * ((z - 25003) / 6) = z := by omega
  have hq_eq : 50005 + 12 * ((z - 25003) / 6) = q := by omega
  exact z_floor_cert ((z - 25003) / 6) hj ⟨hz_eq.symm ▸ hzp, hq_eq.symm ▸ hqp⟩

private theorem pair_budget (S : Finset ℕ) (h25 : ∀ w ∈ S, 25000 ≤ w)
    (hY : ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000)
    {p z : ℕ} (hp : p ∈ S) (hz : z ∈ S) (hne : p ≠ z) :
    25000 * (p + z + 5) ≤ p * z := by
  have hp0 : 0 < p := lt_of_lt_of_le (by decide : 0 < 25000) (h25 p hp)
  have hz0 : 0 < z := lt_of_lt_of_le (by decide : 0 < 25000) (h25 z hz)
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp0
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz0
  have hpair : (1 + 5 / (p : ℚ)) * (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := by
    calc
      _ = ∏ x ∈ ({p, z} : Finset ℕ), (1 + 5 / (x : ℚ)) := by simp [hne]
      _ ≤ ∏ x ∈ S, (1 + 5 / (x : ℚ)) :=
        Finset.prod_le_prod_of_subset_of_one_le
          (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hz⟩)
          (fun x _ => by positivity)
          (fun x _ _ => le_add_of_nonneg_right (by positivity))
      _ ≤ _ := hY
  have he : (1 + 5 / (p : ℚ)) * (1 + 5 / (z : ℚ)) =
      ((p : ℚ) + 5) * ((z : ℚ) + 5) / ((p : ℚ) * z) := by
    field_simp
  rw [he, div_le_iff₀ (mul_pos hpq hzq)] at hpair
  have hb : (25000 : ℚ) * ((p : ℚ) + z + 5) ≤ (p : ℚ) * z := by nlinarith
  exact_mod_cast hb

private lemma z_ge_27509_of_274177 {S : Finset ℕ} (h25 : ∀ w ∈ S, 25000 ≤ w)
    (hY : ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000)
    {z : ℕ} (hzlt : z < 63473) (hzS : z ∈ S) (h274 : 274177 ∈ S) : 27509 ≤ z := by
  have hb := pair_budget S h25 hY h274 hzS (by omega)
  omega

private lemma z_ge_30578_of_137089 {S : Finset ℕ} (h25 : ∀ w ∈ S, 25000 ≤ w)
    (hY : ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000)
    {z : ℕ} (hzlt : z < 63473) (hzS : z ∈ S) (h137 : 137089 ∈ S) : 30578 ≤ z := by
  have hb := pair_budget S h25 hY h137 hzS (by omega)
  omega

private lemma mod_128_dichotomy {a : ℕ} (h64 : 64 ∣ a) (hle : 64 ≤ a) :
    (128 ∣ a ∧ 128 ≤ a) ∨ a % 128 = 64 := by
  omega

private lemma one_le_of_ge_64 {a : ℕ} (hle : 64 ≤ a) : 1 ≤ a := by
  omega

private lemma eq_64_mul_odd {a : ℕ} (hm : a % 128 = 64) :
    a = 64 * (2 * (a / 128) + 1) := by
  omega

def H1 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w) →
    ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ w ∈ N, w.Prime ∧ 128 ≤ w ∧ N.card + 3 ≤ w) →
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ w ∈ N, w ∣ 2 ^ padicValNat 2 n + 1 ∧ w % 3 = 2) ∧
      ∀ w ∈ N, w % 3 = 2 → Even (n.factorization w)) →
    128 ∣ padicValNat 2 n → 128 ≤ padicValNat 2 n →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000 → (∀ w ∈ S, 25000 ≤ w) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let window := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → 25111 ≤ (z : ℕ) → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → q % 12 = 1 →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w) →
    ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ w ∈ N, w.Prime ∧ 128 ≤ w ∧ N.card + 3 ≤ w) →
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ w ∈ N, w ∣ 2 ^ padicValNat 2 n + 1 ∧ w % 3 = 2) ∧
      ∀ w ∈ N, w % 3 = 2 → Even (n.factorization w)) →
    padicValNat 2 n % 128 = 64 → 64 ≤ padicValNat 2 n →
    274177 ∈ S → 67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000 → (∀ w ∈ S, 25000 ≤ w) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let window := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → 27509 ≤ (z : ℕ) → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → q % 12 = 1 →
      padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w) →
    ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ w ∈ N, w.Prime ∧ 128 ≤ w ∧ N.card + 3 ≤ w) →
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ w ∈ N, w ∣ 2 ^ padicValNat 2 n + 1 ∧ w % 3 = 2) ∧
      ∀ w ∈ N, w % 3 = 2 → Even (n.factorization w)) →
    padicValNat 2 n % 128 = 64 → 64 ≤ padicValNat 2 n →
    274177 ∣ n → ¬ 274177 ^ 2 ∣ n → 137089 ∈ S →
    67280421310721 ∈ S → Even (n.factorization 67280421310721) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000 → (∀ w ∈ S, 25000 ≤ w) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let window := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → 30578 ≤ (z : ℕ) → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → q % 12 = 1 →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 z
  obtain ⟨A1, hA1⟩ := h1 z
  obtain ⟨A2, hA2⟩ := h2 z
  obtain ⟨A3, hA3⟩ := h3 z
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN h64 h64le
    h31 h223 h607 h3967 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
    window q hwin hq50 huniq hzS hlink hz3 hq12
  have hzp : (z : ℕ).Prime := ((hS z).mp hzS).1
  have hz25111 : 25111 ≤ (z : ℕ) := z_ge_25111 (hS25000 z hzS) hz3 hzp hwin.2.1 hlink
  rcases mod_128_dichotomy h64 h64le with ⟨h128, h128le⟩ | hm128
  · exact le_trans
      (hA1 n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN h128 h128le
        h31 h223 h607 h3967 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
        q hwin hq50 huniq hzS hz25111 hlink hz3 hq12)
      (le_max_left A1 (max A2 A3))
  · have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (one_le_of_ge_64 h64le)
    obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hUP hS h2
    obtain ⟨S1, S5, S2, _, _, _, _, _⟩ := facts hP hK E
    have not_in_S {r : ℕ} (hr : r < 25000) : r ∉ S := fun hs => (not_le.mpr hr) (hS25000 r hs)
    have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by norm_num, h5, not_in_S (by norm_num)⟩
    have m19 : 19 ∈ P := (hmem 19).mpr ⟨by norm_num, by norm_num, h19, not_in_S (by norm_num)⟩
    have hf6_dvd : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      have heq := eq_64_mul_odd hm128
      have hodd := odd_mult (c := 64) (m := 2 * (padicValNat 2 n / 128) + 1)
        ⟨padicValNat 2 n / 128, rfl⟩
      rwa [← heq] at hodd
    have hf6_fac : (2 : ℕ) ^ 64 + 1 = 274177 * 67280421310721 := by norm_num
    have hd1 : 274177 ∣ 2 ^ padicValNat 2 n + 1 :=
      (Dvd.intro 67280421310721 hf6_fac.symm).trans hf6_dvd
    have hd2 : 67280421310721 ∣ 2 ^ padicValNat 2 n + 1 :=
      (Dvd.intro_left 274177 hf6_fac.symm).trans hf6_dvd
    have hsC : 67280421310721 ∈ S := by
      by_contra hNC
      have hpC := S5 67280421310721 prime_67280421310721 (by norm_num) hNC hd2
      have heq := S2 3 (by norm_num) (by norm_num) (not_in_S (by norm_num))
        67280421310721 hpC 5 m5 (by norm_num) (by norm_num)
      exact absurd heq (by norm_num)
    have hevC : Even (n.factorization 67280421310721) := by
      have hNS := hN S (Finset.Subset.refl S)
        (fun w hw => ⟨((hS w).mp hw).1, (hS128 w hw).1, (hS128 w hw).2⟩) hSprod
      exact hNS.2 67280421310721 hsC (by norm_num)
    by_cases hs274 : 274177 ∈ S
    · have hz27509 : 27509 ≤ (z : ℕ) :=
        z_ge_27509_of_274177 hS25000 hSprod5 z.isLt hzS hs274
      exact le_trans
        (hA2 n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN hm128 h64le
          hs274 hsC hevC h31 h223 h607 h3967 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
          q hwin hq50 huniq hzS hz27509 hlink hz3 hq12)
        ((le_max_left A2 A3).trans (le_max_right A1 (max A2 A3)))
    · have hp274 : 274177 ∈ P := S5 274177 (by norm_num) (by norm_num) hs274 hd1
      have hdvd274 : 274177 ∣ n := ((hmem 274177).mp hp274).2.2.1
      have hnsq274 : ¬ 274177 ^ 2 ∣ n := fun hsq =>
        hs274 ((hS 274177).mpr ⟨by norm_num, by norm_num, hsq⟩)
      have hs137 : 137089 ∈ S := by
        by_contra hN137
        have hp137 := S1 137089 (by norm_num) (by norm_num) hN137 274177 hp274 (by norm_num)
        have heq := S2 5 (by norm_num) (by norm_num) (not_in_S (by norm_num))
          137089 hp137 19 m19 (by norm_num) (by norm_num)
        exact absurd heq (by norm_num)
      have hz30578 : 30578 ≤ (z : ℕ) :=
        z_ge_30578_of_137089 hS25000 hSprod5 z.isLt hzS hs137
      exact le_trans
        (hA3 n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN hm128 h64le
          hdvd274 hnsq274 hs137 hsC hevC h31 h223 h607 h3967 hSprod5 hS25000
          h8191 h7933 h16381 h19423 hsmall q hwin hq50 huniq hzS hz30578 hlink hz3 hq12)
        ((le_max_right A2 A3).trans (le_max_right A1 (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2_H1_R1
