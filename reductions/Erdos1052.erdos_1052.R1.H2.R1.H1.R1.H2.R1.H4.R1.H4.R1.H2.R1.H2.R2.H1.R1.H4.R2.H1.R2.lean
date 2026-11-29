import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2

/-!
# A forced prime successor in the single-53 case of Erdős 1052

Credit: @ryouiki.

The exponent of 53 is divisible by 262144. The odd part of the exceptional
factor supplies a prime q whose fourth power differs from one modulo 53.
It follows that 53 does not divide q + 1. The simple prime balance then makes
(q + 1) / 2 squarefree. Since q is one modulo 1572864, at least one prime
factor r of (q + 1) / 2 is outside the thirteen primes listed below. The two
remaining valuation bounds distinguish whether r is its only prime factor.
-/


-- Partial result for the 53 branch of Erdős 1052.
-- Primality certificates and the factor-chain argument for layers 5–9 and 13–17
-- follow @7fff-zip's reductions. Layers 10–11 follow @stubbi.
-- For layer 12, the forced prime 6279254532097 forces 6761, whose successor
-- supplies a second factor of 3 alongside the contribution from 5.
namespace OMA.ExceptionalExponent53

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  five_dvd_two_pow_add_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 25000 in
private theorem prime_20887 : Nat.Prime 20887 := by
  apply prime_of_cert 20887 3 [2, 3, 59, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_25601 : Nat.Prime 25601 := by
  apply prime_of_cert 25601 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_36353 : Nat.Prime 36353 := by
  apply prime_of_cert 36353 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_65537 : Nat.Prime 65537 := by
  apply prime_of_cert 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_786433 : Nat.Prime 786433 := by
  apply prime_of_cert 786433 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_937429 : Nat.Prime 937429 := by
  apply prime_of_cert 937429 2 [2, 2, 3, 191, 409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_1376257 : Nat.Prime 1376257 := by
  apply prime_of_cert 1376257 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_2752513 : Nat.Prime 2752513 := by
  apply prime_of_cert 2752513 20 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_3237889 : Nat.Prime 3237889 := by
  apply prime_of_cert 3237889 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_4386271 : Nat.Prime 4386271 := by
  apply prime_of_cert 4386271 6 [2, 3, 5, 7, 20887] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_20887
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_497221633 : Nat.Prime 497221633 := by
  apply prime_of_cert 497221633 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 281] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_983826433 : Nat.Prime 983826433 := by
  apply prime_of_cert 983826433 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_78455307869 : Nat.Prime 78455307869 := by
  apply prime_of_cert 78455307869 2 [2, 2, 7, 7, 7, 61, 937429] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_937429
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_3206568320177992037683 : Nat.Prime 3206568320177992037683 := by
  apply prime_of_cert 3206568320177992037683 2 [2, 3, 1553, 4386271, 78455307869] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_4386271
    | exact prime_78455307869
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_3283525959862263846587393 : Nat.Prime 3283525959862263846587393 := by
  apply prime_of_cert 3283525959862263846587393 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3206568320177992037683] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_3206568320177992037683
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_652943 : Nat.Prime 652943 := by
  apply prime_of_cert 652943 5 [2, 137, 2383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_8745518543 : Nat.Prime 8745518543 := by
  apply prime_of_cert 8745518543 5 [2, 37, 181, 652943] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact prime_652943
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_268662329640961 : Nat.Prime 268662329640961 := by
  apply prime_of_cert 268662329640961 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 8745518543] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_8745518543
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_160201 : Nat.Prime 160201 := by
  apply prime_of_cert 160201 7 [2, 2, 2, 3, 3, 5, 5, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_11534473 : Nat.Prime 11534473 := by
  apply prime_of_cert 11534473 5 [2, 2, 2, 3, 3, 160201] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_160201
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_692068381 : Nat.Prime 692068381 := by
  apply prime_of_cert 692068381 6 [2, 2, 3, 5, 11534473] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_11534473
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_25995071489 : Nat.Prime 25995071489 := by
  apply prime_of_cert 25995071489 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 59, 263, 409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_25759 : Nat.Prime 25759 := by
  apply prime_of_cert 25759 3 [2, 3, 3, 3, 3, 3, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 25000 in
private theorem prime_6279254532097 : Nat.Prime 6279254532097 := by
  apply prime_of_cert 6279254532097 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 109, 25759] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_25759
    | norm_num

private theorem square_residue53 (p k : ℕ) :
    53 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (53 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      53 ^ (2 ^ (k + 1)) % p = ((53 ^ (2 ^ k) % p) * (53 ^ (2 ^ k) % p)) % p := by
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']

private theorem next_power {b e : ℕ} (div : b ∣ e) (excluded : e % (2 * b) ≠ b) : 2 * b ∣ e := by
  obtain ⟨k, rfl⟩ := div
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨j, by rw [hj]; ring⟩
  · exfalso
    apply excluded
    by_cases hb : b = 0
    · simp [hb]
    have eq : b * k = 2 * b * j + b := by rw [hj]; ring
    rw [eq, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (by omega : b < 2 * b)]

set_option maxRecDepth 65536 in
private theorem exponent_multiple_of_262144 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p)
    (ha4 : a % 4 = 2) (h13P : 13 ∈ P) (h32 : e % 32 = 0) :
    262144 ∣ e := by
  have hnz : ∀ {c : ℕ}, c ≠ 53 → c ∉ ({53} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨child, seed2, unique, lock2, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 53)) E
  have h5m : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by decide) (hnz (by decide)) h5m
  have hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := lock2 5 (by norm_num) (by decide) (hnz (by decide)) h5m
  have three (p : ℕ) (h3 : 3 ∣ p + 1) (hne : p ≠ 5) : p ∉ P :=
    fun hp => hne (unique 3 (by norm_num) (by decide) (hnz (by decide)) p hp 5 h5P h3 (by decide))
  have five (p : ℕ) (hd : 5 ∣ p + 1) : p ∉ P :=
    fun hp => hc5 p hp hd
  have seven (p : ℕ) (h7 : 7 ∣ p + 1) (hne : p ≠ 13) : p ∉ P :=
    fun hp => hne (unique 7 (by norm_num) (by decide) (hnz (by decide)) p hp 13 h13P h7 (by decide))
  have chain (q p : ℕ) (hq : q.Prime) (hqk : q ≠ 2 ∧ q ≠ 53) (hd : q ∣ p + 1)
      (absent : q ∉ P) : p ∉ P := fun hp =>
    absent (child q hq hqk.1 (hnz hqk.2) p hp hd)
  have reject (v p : ℕ) (hp : p.Prime) (hk : p ≠ 2 ∧ p ≠ 53)
      (res : ((1 % p) + ((fun x : ℕ => (x * x) % p)^[v]) (53 % p)) % p = 0)
      (absent : p ∉ P) : e % (2 * 2 ^ v) ≠ 2 ^ v := by
    intro he
    have hd : p ∣ 1 + 53 ^ (2 ^ v) := Nat.dvd_iff_mod_eq_zero.mpr (by
      rw [Nat.add_mod, square_residue53]; exact res)
    exact absent (seed p hp hk.1 (hnz hk.2)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z := 53) he)))
  have h5 : e % 64 ≠ 32 := reject 5 3283525959862263846587393 prime_3283525959862263846587393 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h6 : e % 128 ≠ 64 := reject 6 3237889 prime_3237889 ⟨by decide, by decide⟩
    (by decide +kernel) (five _ (by norm_num))
  have h7 : e % 256 ≠ 128 := reject 7 257 (by norm_num) ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h8 : e % 512 ≠ 256 := reject 8 36353 prime_36353 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h9 : e % 1024 ≠ 512 := reject 9 25601 prime_25601 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h10 : e % 2048 ≠ 1024 := reject 10 268662329640961 prime_268662329640961 ⟨by decide, by decide⟩
    (by decide +kernel)
    (chain 692068381 268662329640961 prime_692068381 ⟨by decide, by decide⟩ (by decide)
      (chain 71 692068381 (by norm_num) ⟨by decide, by decide⟩ (by decide)
        (three _ (by decide) (by decide))))
  have h11 : e % 4096 ≠ 2048 := reject 11 25995071489 prime_25995071489 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by decide) (by decide))
  have h12 : e % 8192 ≠ 4096 := reject 12 6279254532097 prime_6279254532097 ⟨by decide, by decide⟩
    (by decide +kernel)
    (chain 6761 6279254532097 (by norm_num) ⟨by decide, by decide⟩ (by decide)
      (three _ (by decide) (by decide)))
  have h13 : e % 16384 ≠ 8192 := reject 13 497221633 prime_497221633 ⟨by decide, by decide⟩
    (by decide +kernel) (seven _ (by norm_num) (by decide))
  have h14 : e % 32768 ≠ 16384 := reject 14 65537 prime_65537 ⟨by decide, by decide⟩
    (by decide +kernel) (three _ (by norm_num) (by decide))
  have h15 : e % 65536 ≠ 32768 := reject 15 2752513 prime_2752513 ⟨by decide, by decide⟩
    (by decide +kernel)
    (chain 1376257 2752513 prime_1376257 ⟨by decide, by decide⟩ (by norm_num)
      (chain 1231 1376257 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (seven _ (by norm_num) (by decide))))
  have h16 : e % 131072 ≠ 65536 := reject 16 983826433 prime_983826433 ⟨by decide, by decide⟩
    (by decide +kernel) (chain 173 983826433 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (three _ (by norm_num) (by decide)))
  have h17 : e % 262144 ≠ 131072 := reject 17 786433 prime_786433 ⟨by decide, by decide⟩
    (by decide +kernel) (chain 11 786433 (by norm_num) ⟨by decide, by decide⟩ (by norm_num) (three _ (by norm_num) (by decide)))
  have d5 : 32 ∣ e := Nat.dvd_iff_mod_eq_zero.mpr h32
  have d6 : 64 ∣ e := next_power d5 h5
  have d7 : 128 ∣ e := next_power d6 h6
  have d8 : 256 ∣ e := next_power d7 h7
  have d9 : 512 ∣ e := next_power d8 h8
  have d10 : 1024 ∣ e := next_power d9 h9
  have d11 : 2048 ∣ e := next_power d10 h10
  have d12 : 4096 ∣ e := next_power d11 h11
  have d13 : 8192 ∣ e := next_power d12 h12
  have d14 : 16384 ∣ e := next_power d13 h13
  have d15 : 32768 ∣ e := next_power d14 h14
  have d16 : 65536 ∣ e := next_power d15 h15
  have d17 : 131072 ∣ e := next_power d16 h16
  exact next_power d17 h17

/-- Excludes valuations 5 through 17 of the exponent of 53. -/
theorem exceptional_exponent_divisible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (ha : padicValNat 2 n % 4 = 2)
    (h13 : 13 ∣ n) : 262144 ∣ n.factorization 53 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h53n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h53pf : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h53n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h53pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  apply exponent_multiple_of_262144 hP E ha _ he
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
    ⟨by norm_num, h13, hn0⟩⟩, by simp⟩

/-- In particular, the exponent of 53 cannot have 2-adic valuation 12. -/
theorem exceptional_exponent_ne_layer_twelve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (ha : padicValNat 2 n % 4 = 2) (h13 : 13 ∣ n) :
    n.factorization 53 % 8192 ≠ 4096 := by
  intro h
  have he : n.factorization 53 % 32 = 0 := by omega
  obtain ⟨k, hk⟩ := exceptional_exponent_divisible hn hS he ha h13
  omega

end OMA.ExceptionalExponent53

namespace OMA.ExceptionalPrimeResidue

lemma power_mod_of_prime_divisors {r k : ℕ} (hr : 0 < r)
    (h : ∀ p : ℕ, p.Prime → p ∣ r → p ^ k % 53 = 1) : r ^ k % 53 = 1 := by
  induction r using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime p hp => exact h p hp (dvd_refl p)
  | mul a b ha hb =>
    have h₁ := ha (Nat.pos_of_mul_pos_right hr)
      (fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b))
    have h₂ := hb (Nat.pos_of_mul_pos_left hr)
      (fun p hp hpb => h p hp (dvd_mul_of_dvd_right hpb a))
    rw [mul_pow, Nat.mul_mod, h₁, h₂]

/-- The prime divisors of the odd part of the repeated source cannot all have
order dividing `k` modulo 53 unless the residue 27 also has this property. -/
theorem witness {e k : ℕ} (he : 0 < e) (hk : 27 ^ k % 53 ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (53 ^ e + 1) / 2 ∧ p ^ k % 53 ≠ 1 := by
  let r := (53 ^ e + 1) / 2
  have ho : Odd (53 ^ e : ℕ) := (by decide : Odd (53 : ℕ)).pow
  obtain ⟨b, hb⟩ := ho
  have hr : 0 < r := by dsimp [r]; omega
  have h2 : 2 * r = 53 ^ e + 1 := by dsimp [r]; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hmod : r % 53 = 27 := by
    rw [pow_succ] at h2
    omega
  by_contra! hnone
  have hpow := power_mod_of_prime_divisors hr hnone
  have heq : r ≡ 27 [MOD 53] := hmod
  have hpowers : 27 ^ k % 53 = r ^ k % 53 := (heq.pow k).symm
  exact hk (hpowers.trans hpow)

/-- At least one simple prime supplied by `53^e + 1` has order divisible by
13 modulo 53, so it cannot return a factor of 53 through its successor. -/
theorem prime_not_returning_53 {e : ℕ} (he : 0 < e) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (53 ^ e + 1) / 2 ∧ p ^ 4 % 53 ≠ 1 ∧ ¬ 53 ∣ p + 1 := by
  obtain ⟨p, hp, hd, hk⟩ := witness (k := 4) he (by decide)
  refine ⟨p, hp, hd, hk, ?_⟩
  intro hs
  have hmod : p ≡ 52 [MOD 53] := by change p % 53 = 52; omega
  exact hk ((hmod.pow 4).trans (by decide : 52 ^ 4 ≡ 1 [MOD 53]))

end OMA.ExceptionalPrimeResidue

namespace OMA.Source53Progression

-- The multiplicative-order and progression lemmas are from the merged
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R2 by CosmicMuffin.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)


theorem dyadic_core_order {q z e t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ 1 + z ^ e) (ht : 2 ^ t ∣ e) : 2 ^ (t + 1) ∣ q - 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, rfl⟩ := ht
  let x := (z : ZMod q) ^ m
  have hneg : x ^ 2 ^ t = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdiv
    push_cast at h0
    rw [mul_comm (2 ^ t) m, pow_mul] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hhalf : x ^ 2 ^ t ≠ 1 := by
    rw [hneg]
    intro heq
    apply htwo
    linear_combination (-1 : ZMod q) * heq
  have hfull : x ^ 2 ^ (t + 1) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow (by positivity : 2 ^ (t + 1) ≠ 0)] at hfull
    exact zero_ne_one hfull
  have hord : orderOf x = 2 ^ (t + 1) := orderOf_eq_prime_pow hhalf hfull
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx

theorem unitary_core_prime_progression {n z q t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz11 : 11 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h5 : 5 ∣ n) (h4 : 4 ∣ n.factorization z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ 1 + z ^ n.factorization z)
    (ht : 2 ^ t ∣ n.factorization z) : q % 3 = 1 ∧ 3 * 2 ^ (t + 1) ∣ q - 1 := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hepos := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have hqz : q ≠ z := by
    rintro rfl
    have h1 := (Nat.dvd_add_left (dvd_pow_self q hepos.ne')).mp hdiv
    exact hq.not_dvd_one h1
  have h8 : 8 ∣ q - 1 := dyadic_core_order (t := 2) hq hq2 hdiv h4
  have hqpos := hq.two_le
  have hq3 : q ≠ 3 := by omega
  have hq5 : q ≠ 5 := by omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega) hsimple
  obtain ⟨_, _, unique, _, _, _, core, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hqP := core q hq hq2 (by simpa using hqz) hdiv
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn.2.ne'⟩⟩,
      by simpa using (show 5 ≠ z by omega)⟩
  have hres : q % 3 = 1 := by
    have hn0 : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
    have hn2 : ¬ 3 ∣ q + 1 := fun hd =>
      hq5 (unique 3 Nat.prime_three (by decide) (by simp; omega) q hqP 5 h5P hd (by decide))
    omega
  refine ⟨hres, ?_⟩
  have hcop : Nat.Coprime 3 (2 ^ (t + 1)) := (by decide : Nat.Coprime 3 2).pow_right _
  exact hcop.mul_dvd_of_dvd_of_dvd (by omega) (dyadic_core_order hq hq2 hdiv ht)

end OMA.Source53Progression

namespace OMA.OutsideKnownCore

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
/-- A squarefree half-successor in this progression needs a prime outside
the forced core and the first supplier alternatives. -/
theorem exists_prime_outside {u : ℕ} (hu : 1 < u) (hmod : u % 786432 = 1)
    (hfree : ∀ p : ℕ, p.Prime → ¬ p * p ∣ u) :
    ∃ r : ℕ, r.Prime ∧ r ∣ u ∧
      r ∉ ({3, 5, 7, 13, 127, 211, 421, 3391, 6781, 8191, 13567, 16381, 53887} : Finset ℕ) := by
  let core : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 8191, 13567, 16381, 53887}
  have cert : ∀ s ∈ core.powerset, (∏ p ∈ s, p) % 786432 = 1 → s = ∅ := by
    dsimp only [core]
    decide +kernel
  have hsq : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr hfree
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  by_contra! h
  have hsub : u.primeFactors ⊆ core := by
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hp' hd
  have hempty := cert _ (Finset.mem_powerset.mpr hsub) (by rwa [hprod])
  rw [hempty] at hprod
  simp at hprod
  omega

end OMA.OutsideKnownCore


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The exceptional component supplies a prime whose odd half-successor is a single prime. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    262144 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 3391 ∣ n →
    ∀ q r : ℕ, q.Prime → q ∣ (53 ^ n.factorization 53 + 1) / 2 → q ∣ n →
    q ^ 4 % 53 ≠ 1 → ¬ 53 ∣ q + 1 → 1572864 ∣ q - 1 →
    r.Prime → r ∣ n → r ∉ ({3,5,7,13,127,211,421,3391,6781,8191,13567,16381,53887} : Finset ℕ) →
    q + 1 = 2 * r → padicValNat 2 n ≤ A

/-- The same source supplies a prime whose half-successor uses two distinct simple primes. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    262144 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 3391 ∣ n →
    ∀ q r s : ℕ, q.Prime → q ∣ (53 ^ n.factorization 53 + 1) / 2 → q ∣ n →
    q ^ 4 % 53 ≠ 1 → ¬ 53 ∣ q + 1 → 1572864 ∣ q - 1 →
    r.Prime → s.Prime → r ≠ s → r ∣ n → s ∣ n →
    r ∉ ({3,5,7,13,127,211,421,3391,6781,8191,13567,16381,53887} : Finset ℕ) →
    r * s ∣ (q + 1) / 2 →
    padicValNat 2 n ≤ A

theorem second_factor {u r : ℕ} (hneq : u ≠ r) (hru : r ∣ u)
    (hfree : ¬ r * r ∣ u) : ∃ s : ℕ, s.Prime ∧ r ≠ s ∧ r * s ∣ u := by
  obtain ⟨b, hb⟩ := hru
  have hb1 : b ≠ 1 := by rintro rfl; simp_all
  obtain ⟨s, hs, hsb⟩ := Nat.exists_prime_and_dvd hb1
  have hrs : r * s ∣ u := by rw [hb]; exact mul_dvd_mul_left r hsb
  refine ⟨s, hs, ?_, hrs⟩
  rintro rfl
  exact hfree hrs

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hS he32 h20 h28 ha hc h3391
  have hz : Nat.Prime 53 := by decide
  obtain ⟨h53, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have he := OMA.ExceptionalExponent53.exceptional_exponent_divisible hn hS he32 ha
    (hc 13 (by decide))
  have hepos := hz.factorization_pos_of_dvd hn.2.ne' h53
  obtain ⟨q, hq, hd, horder, hno53⟩ :=
    OMA.ExceptionalPrimeResidue.prime_not_returning_53 hepos
  have hmod := (show 53 ≡ 1 [MOD 4] by decide).pow (n.factorization 53)
  simp only [one_pow] at hmod
  change 53 ^ n.factorization 53 % 4 = 1 at hmod
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hhalf : 2 * ((53 ^ n.factorization 53 + 1) / 2) = 53 ^ n.factorization 53 + 1 := by omega
  have hd' : q ∣ 1 + 53 ^ n.factorization 53 := by
    rw [add_comm, ← hhalf]
    exact dvd_mul_of_dvd_right hd 2
  have hq53 : q ≠ 53 := by
    rintro rfl
    exact hz.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self 53 hepos.ne')).mp hd')
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, h53, hn.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨child, seed, _, _, _, noSquare, from53, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have mem_dvd : ∀ {p : ℕ}, p ∈ (n.primeFactors.erase 2).filter
      (fun r => ¬ r ∈ ({53} : Finset ℕ)) → p ∣ n :=
    fun hp => (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have h5n := mem_dvd (seed 5 Nat.prime_five (by decide) (by decide) (five_dvd_two_pow_add_one ha))
  have hqP := from53 q hq hq2 (by simpa using hq53) hd'
  obtain ⟨_, hprog⟩ := OMA.Source53Progression.unitary_core_prime_progression
    (t := 18) hn hz (by decide) hS h5n (by omega) hq hq2 hd' he
  change 1572864 ∣ q - 1 at hprog
  let u := (q + 1) / 2
  have hqlo := hq.two_le
  have hu : 1 < u := by dsimp [u]; omega
  have hqu : q + 1 = 2 * u := by dsimp [u]; omega
  have huodd : ¬ 2 ∣ u := by dsimp [u]; omega
  have as_child {r : ℕ} (hr : r.Prime) (hru : r ∣ u) :
      r ∣ n ∧ ¬ r * r ∣ u := by
    have two : r ≠ 2 := fun eq => huodd (eq ▸ hru)
    have plus : r ∣ q + 1 := by rw [hqu]; exact dvd_mul_of_dvd_right hru 2
    have exc : r ≠ 53 := fun eq => hno53 (eq ▸ plus)
    have out : r ∉ ({53} : Finset ℕ) := by simpa using exc
    refine ⟨mem_dvd (child r hr two out q hqP plus), ?_⟩
    intro sq
    apply noSquare r hr two out q hqP
    rw [hqu]
    exact dvd_mul_of_dvd_right sq 2
  have hfree : ∀ p : ℕ, p.Prime → ¬ p * p ∣ u := by
    intro p hp hsq
    exact (as_child hp ((dvd_mul_right p p).trans hsq)).2 hsq
  have hmodu : u % 786432 = 1 := by dsimp [u]; omega
  obtain ⟨r, hr, hru, hout⟩ := OMA.OutsideKnownCore.exists_prime_outside hu hmodu hfree
  obtain ⟨hrn, hrsq⟩ := as_child hr hru
  by_cases eq : u = r
  · exact (hA n hn hS he h20 h28 ha hc h3391 q r hq hd (mem_dvd hqP) horder hno53 hprog
      hr hrn hout (eq ▸ hqu)).trans (le_max_left A B)
  · obtain ⟨s, hs', hrs, hprod⟩ := second_factor eq hru hrsq
    have hsn := (as_child hs' ((dvd_mul_left s r).trans hprod)).1
    exact (hB n hn hS he h20 h28 ha hc h3391 q r s hq hd (mem_dvd hqP) horder hno53 hprog
      hr hs' hrs hrn hsn hout hprod).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R2_H1_R2
