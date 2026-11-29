import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-!
Refine the branch in which the exponent of 2424833 is 4 modulo 8.
The factor 28740737 has two surviving low-valuation alternatives. In the first,
its fourth power plus one forces a new prime. Its exponent must be a multiple
of 64 by the 7-adic supply and the small-prime exclusions. In the second,
the exponent of 28740737 is already a multiple of 16.
In both cases, some dyadic residues of the other exponents are impossible.
If the exponent of 62343089 is 16 modulo 32, the prime 23297 is repeated
with exponent divisible by 16.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

private theorem certify_prime {p g : ℕ} {F : List (ℕ × ℕ)}
    (hfac : p - 1 = (F.map (fun x => x.1 ^ x.2)).prod)
    (hpow : (g : ZMod p) ^ (p - 1) = 1)
    (hF : ∀ x ∈ F, x.1.Prime ∧ (g : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (g : ZMod p) hpow (fun q hq hd => ?_)
  rw [hfac] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have ⟨hprime, hpow⟩ := hF x hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hqy)
  exact heq.symm ▸ hpow


private theorem prime_82602996330317 : Nat.Prime 82602996330317 := by
  refine certify_prime (g := 2) (F := [(2, 2), (7, 1), (11, 1), (29, 1), (53, 1), (157, 2), (7079, 1)]) (by norm_num) ?_ ?_
  · change ((2 : ZMod 82602996330317) ^ 82602996330316) = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change ((2 : ZMod 82602996330317) ^ 41301498165158) ≠ 1
      have hr : ((2 : ZMod 82602996330317) ^ 41301498165158) = ((82602996330316 : ℕ) : ZMod 82602996330317) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((2 : ZMod 82602996330317) ^ 11800428047188) ≠ 1
      have hr : ((2 : ZMod 82602996330317) ^ 11800428047188) = ((47054000984612 : ℕ) : ZMod 82602996330317) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((2 : ZMod 82602996330317) ^ 7509363302756) ≠ 1
      have hr : ((2 : ZMod 82602996330317) ^ 7509363302756) = ((80150835993438 : ℕ) : ZMod 82602996330317) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((2 : ZMod 82602996330317) ^ 2848379183804) ≠ 1
      have hr : ((2 : ZMod 82602996330317) ^ 2848379183804) = ((41067692678413 : ℕ) : ZMod 82602996330317) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((2 : ZMod 82602996330317) ^ 1558547100572) ≠ 1
      have hr : ((2 : ZMod 82602996330317) ^ 1558547100572) = ((59406355524917 : ℕ) : ZMod 82602996330317) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((2 : ZMod 82602996330317) ^ 526133734588) ≠ 1
      have hr : ((2 : ZMod 82602996330317) ^ 526133734588) = ((56013738923663 : ℕ) : ZMod 82602996330317) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((2 : ZMod 82602996330317) ^ 11668738004) ≠ 1
      have hr : ((2 : ZMod 82602996330317) ^ 11668738004) = ((61343041773341 : ℕ) : ZMod 82602996330317) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_341162750137317362398702721281 : Nat.Prime 341162750137317362398702721281 := by
  refine certify_prime (g := 7) (F := [(2, 8), (3, 1), (5, 1), (13, 1), (151, 1), (1487, 1), (368471, 1), (82602996330317, 1)]) (by norm_num) ?_ ?_
  · change ((7 : ZMod 341162750137317362398702721281) ^ 341162750137317362398702721280) = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 170581375068658681199351360640) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 170581375068658681199351360640) = ((341162750137317362398702721280 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 113720916712439120799567573760) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 113720916712439120799567573760) = ((96618176068810497353397991435 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 68232550027463472479740544256) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 68232550027463472479740544256) = ((170912968808594237093239490174 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 26243288472101335569130978560) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 26243288472101335569130978560) = ((338697718252847370780362265354 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 2259355961174287168203329280) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 2259355961174287168203329280) = ((30989358951946081197909232759 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 229430228740630371485341440) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 229430228740630371485341440) = ((168498254462904168779296704257 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 925887655032057780391680) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 925887655032057780391680) = ((165686425765711570799092531974 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_82602996330317, ?_⟩
      change ((7 : ZMod 341162750137317362398702721281) ^ 4130149816515840) ≠ 1
      have hr : ((7 : ZMod 341162750137317362398702721281) ^ 4130149816515840) = ((156097924713788931002430920060 : ℕ) : ZMod 341162750137317362398702721281) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_28740737 : Nat.Prime 28740737 := by
  refine certify_prime (g := 3) (F := [(2, 7), (151, 1), (1487, 1)]) (by norm_num) ?_ ?_
  · change ((3 : ZMod 28740737) ^ 28740736) = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change ((3 : ZMod 28740737) ^ 14370368) ≠ 1
      have hr : ((3 : ZMod 28740737) ^ 14370368) = ((28740736 : ℕ) : ZMod 28740737) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((3 : ZMod 28740737) ^ 190336) ≠ 1
      have hr : ((3 : ZMod 28740737) ^ 190336) = ((16834010 : ℕ) : ZMod 28740737) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((3 : ZMod 28740737) ^ 19328) ≠ 1
      have hr : ((3 : ZMod 28740737) ^ 19328) = ((13600684 : ℕ) : ZMod 28740737) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_62343089 : Nat.Prime 62343089 := by
  refine certify_prime (g := 3) (F := [(2, 4), (3896443, 1)]) (by norm_num) ?_ ?_
  · change ((3 : ZMod 62343089) ^ 62343088) = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change ((3 : ZMod 62343089) ^ 31171544) ≠ 1
      have hr : ((3 : ZMod 62343089) ^ 31171544) = ((62343088 : ℕ) : ZMod 62343089) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((3 : ZMod 62343089) ^ 16) ≠ 1
      have hr : ((3 : ZMod 62343089) ^ 16) = ((43046721 : ℕ) : ZMod 62343089) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_9647418577 : Nat.Prime 9647418577 := by
  refine certify_prime (g := 7) (F := [(2, 4), (3, 1), (7229, 1), (27803, 1)]) (by norm_num) ?_ ?_
  · change ((7 : ZMod 9647418577) ^ 9647418576) = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 9647418577) ^ 4823709288) ≠ 1
      have hr : ((7 : ZMod 9647418577) ^ 4823709288) = ((9647418576 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 9647418577) ^ 3215806192) ≠ 1
      have hr : ((7 : ZMod 9647418577) ^ 3215806192) = ((8060658286 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 9647418577) ^ 1334544) ≠ 1
      have hr : ((7 : ZMod 9647418577) ^ 1334544) = ((9105341650 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      change ((7 : ZMod 9647418577) ^ 346992) ≠ 1
      have hr : ((7 : ZMod 9647418577) ^ 346992) = ((2078647725 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [hr]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)


private theorem noSmall {n q : ℕ}
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hq : q.Prime) (hlt : q < 2100)
    (hne : q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ)) : ¬ q ∣ n := by
  intro hd
  exact hne (by simpa using h q hq hd hlt)

private theorem large_divisor : 257 ∣ (341162750137317362398702721281 : ℕ) ^ 128 + 1 := by
  apply dvd_pow_add_one_of_eq (by decide)
  change ((341162750137317362398702721281 : ZMod 257) ^ 128) = ((256 : ℕ) : ZMod 257)
  rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul]
  have h : ((341162750137317362398702721281 : ZMod 257) ^ 64) = ((16 : ℕ) : ZMod 257) := by
    push_cast; reduce_mod_char
  rw [h]
  push_cast; reduce_mod_char

private theorem mid_divisor : 257 ∣ (62343089 : ℕ) ^ 64 + 1 := by
  apply dvd_pow_add_one_of_eq (by decide)
  change ((62343089 : ZMod 257) ^ 64) = ((256 : ℕ) : ZMod 257)
  rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul]
  have h : ((62343089 : ZMod 257) ^ 32) = ((16 : ℕ) : ZMod 257) := by
    push_cast; reduce_mod_char
  rw [h]
  push_cast; reduce_mod_char

private theorem high_divisor : 769 ∣ (9647418577 : ℕ) ^ 128 + 1 := by
  apply dvd_pow_add_one_of_eq (by decide)
  change ((9647418577 : ZMod 769) ^ 128) = ((768 : ℕ) : ZMod 769)
  rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul]
  have h : ((9647418577 : ZMod 769) ^ 64) = ((62 : ℕ) : ZMod 769) := by
    push_cast; reduce_mod_char
  rw [h]
  push_cast; reduce_mod_char

private theorem first_divisor : 257 ∣ (28740737 : ℕ) ^ 128 + 1 := by
  apply dvd_pow_add_one_of_eq (by decide)
  change ((28740737 : ZMod 257) ^ 128) = ((256 : ℕ) : ZMod 257)
  rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul]
  have h : ((28740737 : ZMod 257) ^ 64) = ((16 : ℕ) : ZMod 257) := by
    push_cast; reduce_mod_char
  rw [h]
  push_cast; reduce_mod_char

private theorem force_large {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hno : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n)
    (h223 : 223 ∣ n) (hp : 28740737 ∣ n)
    (he : n.factorization 28740737 % 8 = 4) :
    341162750137317362398702721281 ^ 64 ∣ n ∧ n.factorization 341162750137317362398702721281 % 256 ≠ 128 := by
  have hQ := required_divisor hn prime_28740737 hp (q := 341162750137317362398702721281) (d := 4)
    (prime_341162750137317362398702721281.coprime_iff_not_dvd.mpr (by norm_num)) (by norm_num) he
  have hOdd := excluded_residue_pair hn hS hge prime_341162750137317362398702721281 hQ
    (r := 223) (q := 7) (d := 1) (by norm_num) (by decide) h223 (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  have h2 : 2 ∣ n.factorization 341162750137317362398702721281 :=
    lift_power_of_two (d := 1) (by decide) (one_dvd _) hOdd
  have h4 : 4 ∣ n.factorization 341162750137317362398702721281 :=
    lift_power_of_two (d := 2) (by decide) h2 (excluded_residue hn
      prime_341162750137317362398702721281 hQ (q := 29) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 29) (k := 2) (by decide) (by push_cast; reduce_mod_char))
      (hno 29 (by norm_num) (by decide) (by decide)))
  have h8 : 8 ∣ n.factorization 341162750137317362398702721281 :=
    lift_power_of_two (d := 4) (by decide) h4 (excluded_residue hn
      prime_341162750137317362398702721281 hQ (q := 457) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 457) (k := 4) (by decide) (by push_cast; reduce_mod_char))
      (hno 457 (by norm_num) (by decide) (by decide)))
  have h16 : 16 ∣ n.factorization 341162750137317362398702721281 :=
    lift_power_of_two (d := 8) (by decide) h8 (excluded_residue hn
      prime_341162750137317362398702721281 hQ (q := 17) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 17) (k := 8) (by decide) (by push_cast; reduce_mod_char))
      (hno 17 (by norm_num) (by decide) (by decide)))
  have h32 : 32 ∣ n.factorization 341162750137317362398702721281 :=
    lift_power_of_two (d := 16) (by decide) h16 (excluded_residue hn
      prime_341162750137317362398702721281 hQ (q := 97) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 97) (k := 16) (by decide) (by push_cast; reduce_mod_char))
      (hno 97 (by norm_num) (by decide) (by decide)))
  have h64 : 64 ∣ n.factorization 341162750137317362398702721281 :=
    lift_power_of_two (d := 32) (by decide) h32 (excluded_residue hn
      prime_341162750137317362398702721281 hQ (q := 1601) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 1601) (k := 32) (by decide) (by push_cast; reduce_mod_char))
      (hno 1601 (by norm_num) (by decide) (by decide)))
  exact ⟨power_divides hn prime_341162750137317362398702721281 hQ h64,
    excluded_residue hn prime_341162750137317362398702721281 hQ (d := 128) (q := 257) (by norm_num)
      large_divisor
      (hno 257 (by norm_num) (by decide) (by decide))⟩


private lemma residue_block_23297 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ p ∈ S, 2626 ≤ p)
    (hno : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n)
    (h5 : 5 ∣ n) (hp : (62343089 : ℕ).Prime) (hpn : 62343089 ∣ n)
    (he : n.factorization 62343089 % 32 = 16) :
    23297 ∈ S ∧ 16 ∣ n.factorization 23297 ∧
      n.factorization 23297 % 128 ≠ 64 ∧ n.factorization 23297 % 256 ≠ 128 := by
  have prime23297 : (23297 : ℕ).Prime := by norm_num
  have d23297 : 23297 ∣ n := required_divisor (d := 16) hn hp hpn (by norm_num)
    (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)) he
  have forbidden {q : ℕ} (hq : q.Prime) (hlt : q < 2100)
      (hlist : q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ)) : ¬ q ∣ n :=
    hno q hq hlt hlist
  have e1 : n.factorization 23297 % 2 ≠ 1 :=
    excluded_residue_pair (d := 1) hn hS hge prime23297 d23297
      (r := 5) (by norm_num) (by norm_num) h5 (by norm_num) (by norm_num)
      (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 : n.factorization 23297 % 4 ≠ 2 :=
    excluded_residue (d := 2) hn prime23297 d23297 (q := 41) (by norm_num) (by norm_num)
      (forbidden (by norm_num) (by norm_num) (by decide))
  have e4 : n.factorization 23297 % 8 ≠ 4 :=
    excluded_residue (d := 4) hn prime23297 d23297 (q := 73) (by norm_num) (by norm_num)
      (forbidden (by norm_num) (by norm_num) (by decide))
  have e8 : n.factorization 23297 % 16 ≠ 8 :=
    excluded_residue (d := 8) hn prime23297 d23297 (q := 17) (by norm_num) (by norm_num)
      (forbidden (by norm_num) (by norm_num) (by decide))
  have e64 : n.factorization 23297 % 128 ≠ 64 :=
    excluded_residue (d := 64) hn prime23297 d23297 (q := 641) (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (forbidden (by norm_num) (by norm_num) (by decide))
  have e128 : n.factorization 23297 % 256 ≠ 128 :=
    excluded_residue (d := 128) hn prime23297 d23297 (q := 257) (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (forbidden (by norm_num) (by norm_num) (by decide))
  have h2 : 2 ∣ n.factorization 23297 := lift_power_of_two (d := 1) (by decide) (one_dvd _) e1
  have h4 : 4 ∣ n.factorization 23297 := lift_power_of_two (d := 2) (by decide) h2 e2
  have h8 : 8 ∣ n.factorization 23297 := lift_power_of_two (d := 4) (by decide) h4 e4
  have h16 : 16 ∣ n.factorization 23297 := lift_power_of_two (d := 8) (by decide) h8 e8
  exact ⟨(hS _).mpr ⟨prime23297, by norm_num, power_divides hn prime23297 d23297 h2⟩,
    h16, e64, e128⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    (n.factorization 2424833 % 8 = 4 ∧
      (28740737 ^ 4 ∣ n ∧ 4 ∣ n.factorization 28740737 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 28740737) =
          n.factorization 28740737) ∧
      (62343089 ^ 16 ∣ n ∧ 16 ∣ n.factorization 62343089 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 62343089) =
          n.factorization 62343089) ∧
      (9647418577 ^ 64 ∣ n ∧ 64 ∣ n.factorization 9647418577 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 9647418577) =
          n.factorization 9647418577)) →
    n.factorization 62343089 % 128 ≠ 64 → n.factorization 9647418577 % 256 ≠ 128 →
    (n.factorization 62343089 % 32 = 16 → 23297 ∈ S ∧ 16 ∣ n.factorization 23297 ∧
      n.factorization 23297 % 128 ≠ 64 ∧ n.factorization 23297 % 256 ≠ 128) →
    n.factorization 28740737 % 8 = 4 → 341162750137317362398702721281 ^ 64 ∣ n → n.factorization 341162750137317362398702721281 % 256 ≠ 128 →
    padicValNat 2 n ≤ A


def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    (n.factorization 2424833 % 8 = 4 ∧
      (28740737 ^ 4 ∣ n ∧ 4 ∣ n.factorization 28740737 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 28740737) =
          n.factorization 28740737) ∧
      (62343089 ^ 16 ∣ n ∧ 16 ∣ n.factorization 62343089 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 62343089) =
          n.factorization 62343089) ∧
      (9647418577 ^ 64 ∣ n ∧ 64 ∣ n.factorization 9647418577 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 9647418577) =
          n.factorization 9647418577)) →
    n.factorization 62343089 % 128 ≠ 64 → n.factorization 9647418577 % 256 ≠ 128 →
    (n.factorization 62343089 % 32 = 16 → 23297 ∈ S ∧ 16 ∣ n.factorization 23297 ∧
      n.factorization 23297 % 128 ≠ 64 ∧ n.factorization 23297 % 256 ≠ 128) →
    16 ∣ n.factorization 28740737 → n.factorization 28740737 % 256 ≠ 128 →
    padicValNat 2 n ≤ A



theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  rintro ⟨A1, b1⟩ ⟨A2, b2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hns S hS hadm1 hadm2 h4 h3 h5 h7 h19 hc h16 h32 h31 hf h223 h607 h48
    hthick hcs hcs44 hge hsmall h512 hP hP16 hblock
  have hno (q : ℕ) (hq : q.Prime) (hlt : q < 2100)
      (hne : q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ)) : ¬ q ∣ n :=
    noSmall hf hq hlt hne
  have hp : 28740737 ∣ n := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hblock.2.1.1
  have hq : 62343089 ∣ n := (dvd_pow_self _ (by decide : 16 ≠ 0)).trans hblock.2.2.1.1
  have hr : 9647418577 ∣ n := (dvd_pow_self _ (by decide : 64 ≠ 0)).trans hblock.2.2.2.1
  have hq64 : n.factorization 62343089 % 128 ≠ 64 :=
    excluded_residue hn prime_62343089 hq (d := 64) (q := 257) (by norm_num)
      mid_divisor
      (hno 257 (by norm_num) (by decide) (by decide))
  have hr128 : n.factorization 9647418577 % 256 ≠ 128 :=
    excluded_residue hn prime_9647418577 hr (d := 128) (q := 769) (by norm_num)
      high_divisor
      (hno 769 (by norm_num) (by decide) (by decide))
  have h23297 := residue_block_23297 hn hS hge hno h5 prime_62343089 hq
  by_cases hp4 : n.factorization 28740737 % 8 = 4
  · obtain ⟨hQ, hQ128⟩ := force_large hn hS hge hno h223 hp hp4
    exact (b1 n hn hns S hS hadm1 hadm2 h3 h5 h7 h19 hc h31 hf h223 h607 hthick
      hcs hcs44 hge hsmall h512 hblock hq64 hr128 h23297 hp4 hQ hQ128).trans
      (le_max_left _ _)
  · have hp8 : 8 ∣ n.factorization 28740737 :=
      lift_power_of_two (d := 4) (by decide) hblock.2.1.2.1 hp4
    have hp16 : 16 ∣ n.factorization 28740737 :=
      lift_power_of_two (d := 8) (by decide) hp8 (excluded_residue hn prime_28740737 hp
        (q := 17) (by norm_num)
        (dvd_pow_add_one_of_eq (q := 17) (k := 8) (by decide) (by push_cast; reduce_mod_char))
        (hno 17 (by norm_num) (by decide) (by decide)))
    have hp128 : n.factorization 28740737 % 256 ≠ 128 :=
      excluded_residue hn prime_28740737 hp (d := 128) (q := 257) (by norm_num)
        first_divisor
        (hno 257 (by norm_num) (by decide) (by decide))
    exact (b2 n hn hns S hS hadm1 hadm2 h3 h5 h7 h19 hc h31 hf h223 h607 hthick
      hcs hcs44 hge hsmall h512 hblock hq64 hr128 h23297 hp16 hp128).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
