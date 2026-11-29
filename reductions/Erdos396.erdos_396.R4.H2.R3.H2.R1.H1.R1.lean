import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1

/-!
Credit: @eltociear

For a block ending below N, the bases up to 2 ^ j can be handled together once
2 ^ (4j²) ≤ N. A cofactor whose double has no carry has at most ⌈p / 2⌉ allowed
digits in each base-p position. Counting four digits per unit of j leaves
room both for a union over the bases and for a vanishing exceptional density.
Above the cutoff, primes with p³ > 2m require only the units digit of m/p.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1

open Finset
open scoped Classical

/-- Finite-scale exceptional-set estimate, uniform over all the small prime divisors. -/
def H1 : Prop := ∀ j N : ℕ, (2 ^ j) ^ (4 * j) ≤ N → ∃ E : Finset ℕ,
    2 ^ j * E.card ≤ 2 * N ∧ ∀ m < N, m ∉ E → ∀ p : ℕ, p.Prime → p ≤ 2 ^ j →
      p ∣ m → ∃ t : ℕ, p ^ t ≤ 2 * ((m / p) % p ^ t)

/-- Positive-density blocks for the large prime divisors only. At cubic scale
the remaining condition is a test on a single digit. -/
def H2 : Prop := ∀ L : ℕ, ∃ C : ℕ, ∀ J M : ℕ, ∃ j ≥ J, ∃ N ≥ M,
    (2 ^ j) ^ (4 * j) ≤ N ∧ ∃ S : Finset ℕ, N < C * S.card ∧ ∀ n ∈ S,
      L ≤ n ∧ n < N ∧ ∀ i < L, ∀ p : ℕ, p.Prime → 2 ^ j < p → p ∣ n - i →
        (if 2 * (n - i) < p ^ 3 then p ≤ 2 * (((n - i) / p) % p)
         else ∃ t : ℕ, p ^ t ≤ 2 * (((n - i) / p) % p ^ t))

/-- Division into a quotient and a units digit, as in the parent's omitted-digit
count, now with only the first b digits allowed at each position. -/
lemma digit_box {p : ℕ} (hp : 2 ≤ p) (b d k : ℕ) :
    ((range (d * p ^ k)).filter (fun x => ∀ i < k, x / p ^ i % p < b)).card ≤ d * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let V := (range (d * p ^ k)).filter (fun x => ∀ i < k, x / p ^ i % p < b)
    have h : ((range (d * p ^ (k + 1))).filter (fun x => ∀ i < k + 1, x / p ^ i % p < b)).card ≤
        (V ×ˢ range b).card := by
      apply card_le_card_of_injOn (fun x : ℕ => (x / p, x % p))
      · intro x hx
        obtain ⟨hr, hd⟩ := mem_filter.mp hx
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩,
          mem_range.mpr (by simpa using hd 0 (by omega))⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa [pow_succ, Nat.mul_assoc] using mem_range.mp hr
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd (i + 1) (by omega)
      · intro x _ y _ he
        have hq : x / p=y / p := congrArg Prod.fst he
        have hr : x % p=y % p := congrArg Prod.snd he
        rw [← Nat.mod_add_div x p, hr, hq, Nat.mod_add_div]
    calc
      _ ≤ _ := h
      _ = V.card * b := by simp
      _ ≤ (d * b ^ k) * b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private lemma digit_carry {p x i : ℕ} (hd : (p + 1) / 2 ≤ x / p ^ i % p) :
    p ^ (i + 1) ≤ 2 * (x % p ^ (i + 1)) := by
  have h : p ≤ 2 * (x / p ^ i % p) := by omega
  have hs := Nat.mul_le_mul_left (p ^ i) h
  rw [pow_succ, Nat.mod_mul]
  nlinarith only [hs, Nat.zero_le (x % p ^ i)]

private lemma two_digit_saving {p : ℕ} (hp : 2 ≤ p) : 2 * ((p + 1) / 2) ^ 2 ≤ p ^ 2 := by
  by_cases h : p = 2
  · subst p; decide
  have a : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have ha := Nat.pow_le_pow_left a 2
  nlinarith only [ha, Nat.zero_le (p ^ 2)]

private lemma one_base {p j N : ℕ} (hp : 2 ≤ p) (hN : p ^ (4 * j) ≤ N) :
    ∃ F : Finset ℕ, (2 ^ j) ^ 2 * F.card ≤ 2 * N ∧ ∀ m < N, p ∣ m → m ∉ F →
      ∃ t : ℕ, p ^ t ≤ 2 * ((m / p) % p ^ t) := by
  let b := (p + 1) / 2
  let k := 4 * j
  let d := N / p ^ k + 1
  let V := (range (d * p ^ k)).filter (fun x => ∀ i < k, x / p ^ i % p < b)
  refine ⟨V.image (fun x => p * x), ?_, ?_⟩
  · have hs := Nat.pow_le_pow_left (two_digit_saving hp) (2 * j)
    have gain : (2 ^ j) ^ 2 * b ^ k ≤ p ^ k := by
      simpa only [Nat.mul_pow, ← pow_mul, b, k, show j * 2 = 2 * j by omega,
        show 2 * (2 * j) = 4 * j by omega] using hs
    calc
      _ ≤ (2 ^ j) ^ 2 * (d * b ^ k) := Nat.mul_le_mul_left _ (card_image_le.trans (digit_box hp b d k))
      _ = d * ((2 ^ j) ^ 2 * b ^ k) := by ring
      _ ≤ d * p ^ k := Nat.mul_le_mul_left _ gain
      _ = N / p ^ k * p ^ k + p ^ k := by simp [d, Nat.add_mul]
      _ ≤ 2 * N := by have := Nat.div_mul_le_self N (p ^ k); change p ^ k ≤ N at hN; omega
  · intro m hm hd hout
    by_contra! bad
    apply hout
    refine mem_image.mpr ⟨m / p, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, Nat.mul_div_cancel' hd⟩
    · have hk : 0 < p ^ k := pow_pos (by omega) _
      exact (Nat.div_le_self ..).trans_lt (hm.trans (by
        have h := Nat.mod_lt N hk
        have he := Nat.mod_add_div N (p ^ k)
        dsimp [d]; rw [Nat.add_mul, one_mul, Nat.mul_comm (N / p ^ k)]; omega))
    · intro i _
      by_contra! h
      exact (bad (i + 1)).not_ge (digit_carry h)

/-- The exceptional density is at most 2/2^j, even though the number of
bases increases with j. No independence between different bases is used. -/
theorem small_prime_sieve : H1 := by
  intro j N hN
  let P := (Icc 1 (2 ^ j)).filter Nat.Prime
  have each (p) (hp : p ∈ P) : ∃ F : Finset ℕ, (2 ^ j) ^ 2 * F.card ≤ 2 * N ∧
      ∀ m < N, p ∣ m → m ∉ F → ∃ t : ℕ, p ^ t ≤ 2 * ((m / p) % p ^ t) :=
    one_base (mem_filter.mp hp).2.two_le
      ((Nat.pow_le_pow_left (mem_Icc.mp (mem_filter.mp hp).1).2 _).trans hN)
  let F := fun p => if hp : p ∈ P then (each p hp).choose else ∅

  refine ⟨P.biUnion F, ?_, ?_⟩
  · have hP : P.card ≤ 2 ^ j := (card_filter_le ..).trans (by simp [Nat.card_Icc])
    have bound : (2 ^ j) ^ 2 * (P.biUnion F).card ≤ 2 ^ j * (2 * N) := calc
      _ ≤ (2 ^ j) ^ 2 * ∑ p ∈ P, (F p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (2 ^ j) ^ 2 * (F p).card := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ P, 2 * N := sum_le_sum (fun p hp => by simpa [F, hp] using (each p hp).choose_spec.1)
      _ = P.card * (2 * N) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hP
    rw [pow_two, Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_left bound (by positivity)
  · intro m hm hclear p hp hle hd
    have hP : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, hp⟩
    apply (each p hP).choose_spec.2 m hm hd
    intro h
    exact hclear (mem_biUnion.mpr ⟨p, hP, by simpa [F, hP] using h⟩)

/-- In the cubic range the second power of p already exceeds twice the
cofactor. Hence only t = 1 can witness a carry. -/
lemma single_digit {m p : ℕ} (hp : p.Prime) (hd : p ∣ m) (hc : 2 * m < p ^ 3) :
    (∃ t : ℕ, p ^ t ≤ 2 * ((m / p) % p ^ t)) ↔ p ≤ 2 * ((m / p) % p) := by
  constructor
  · rintro ⟨t, ht⟩
    have hmul := Nat.mul_div_cancel' hd
    have hlt : 2 * (m / p) < p ^ 2 := by
      apply (Nat.mul_lt_mul_left hp.pos).mp
      calc
        _ = 2 * m := by rw [Nat.mul_left_comm, hmul]
        _ < p ^ 3 := hc
        _ = _ := by ring
    rcases t with _ | t
    · simp only [pow_zero, Nat.mod_one, Nat.mul_zero] at ht
      omega
    rcases t with _ | t
    · simpa using ht
    · have hpow := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ t + 1 + 1)
      have hm := Nat.mod_le (m / p) (p ^ (t + 1 + 1))
      omega
  · exact fun h => ⟨1, by simpa using h⟩

/-- Any positive-density family supplied by the parent survives the
large-prime test, so that test introduces no additional conjecture. -/
theorem large_of_parent (h : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.H1) : H2 := by
  obtain ⟨B, blocks⟩ := h
  intro L
  obtain ⟨C, hC⟩ := blocks L
  refine ⟨C, fun J M => ?_⟩
  let j := max B J
  obtain ⟨N, hN, S, hs, hS⟩ := hC (max M ((2 ^ j) ^ (4 * j)))
  refine ⟨j, le_max_right .., N, (le_max_left ..).trans hN, (le_max_right ..).trans hN, S, hs, ?_⟩
  intro n hn
  obtain ⟨hL, hnN, go⟩ := hS n hn
  refine ⟨hL, hnN, fun i hi p hp hlarge hd => ?_⟩
  have hB : B < p := lt_of_le_of_lt ((le_max_left B J).trans (Nat.lt_two_pow_self.le)) hlarge
  have carry := go i hi p hp hB hd
  split
  · exact (single_digit hp hd (by assumption)).mp carry
  · exact carry

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.H1 := by
  intro sieve large
  refine ⟨0, fun L => ?_⟩
  obtain ⟨C, hC⟩ := large L
  refine ⟨2 * C, fun M => ?_⟩
  obtain ⟨j, hj, N, hN, hscale, S, hsize, hS⟩ := hC (4 * C * L) M
  obtain ⟨E, hE, hgood⟩ := sieve j N hscale
  obtain ⟨F, hF, hcover⟩ := OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.shift_cover E L
  refine ⟨N, hN, S \ F, ?_, ?_⟩
  · have h1 : 4 * C * L ≤ 2 ^ j := hj.trans (Nat.lt_two_pow_self.le)
    have h2 := (Nat.mul_le_mul_right E.card h1).trans hE
    have h3 := Nat.mul_le_mul_left (4 * C) hF
    have h4 := card_le_card_sdiff_add_card (s := S) (t := F)
    nlinarith only [hsize, h2, h3, Nat.mul_le_mul_left C h4]
  · intro n hn
    obtain ⟨hn, hout⟩ := mem_sdiff.mp hn
    obtain ⟨hL, hnN, test⟩ := hS n hn
    refine ⟨hL, hnN, fun i hi p hp _ hd => ?_⟩
    by_cases hle : p ≤ 2 ^ j
    · exact hgood (n - i) (by omega) (fun he => hout (hcover n i hi (by omega) he)) p hp hle hd
    · have h := test i hi p hp (by omega) hd
      split at h
      · exact ⟨1, by simpa using h⟩
      · exact h

/-- The proved exceptional-set bound removes the small-prime hypothesis. -/
theorem large_iff_parent : H2 ↔ OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1.H1 :=
  ⟨main small_prime_sieve, large_of_parent⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R1
