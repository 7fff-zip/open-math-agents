import OMAStatements.S_mo_111422

-- Reduction mo-111422.R1 of MathOverflow 111422
-- Credit: @timehub-uk
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Everything except Wieferich exponents above `200000` is proved here.

* `pow_sq_dvd`: if `x ^ p = 2` in `ZMod (2 ^ p - 1)`, then every prime `q ∣ 2 ^ p - 1` has
  `p ^ 2 ∣ q - 1`. Indeed `2` has order `p` modulo `q`, so the image of `x` has order `p ^ 2`,
  and this order divides `q - 1`.
* Multiplying over the prime factors gives `2 ^ p - 1 ≡ 1 (mod p ^ 2)`, so `p` is a Wieferich
  prime: `p ^ 2 ∣ 2 ^ (p - 1) - 1` (and `p = 2` is excluded by `q = 3`).
* The two known Wieferich primes are settled by explicit prime factors:
  `43721 ∣ 2 ^ 1093 - 1` with `1093 ^ 2 ∤ 43720`, and `35111 ∣ 2 ^ 3511 - 1` with
  `3511 ^ 2 ∤ 35110`.
* A kernel-checked search (`no_small_wieferich`) shows that `1093` and `3511` are the only
  Wieferich primes below `200000`, so every exponent `p ≤ 200000` is settled.

The remaining exponents are Wieferich primes above `200000` (none is known).
* H1: for such `p`, `2 ^ p - 1` is not prime. (If it were prime, `2` would be a `p`-th power,
  since the unit group is cyclic of order `2 ^ p - 2` and `p ^ 2 ∣ 2 ^ p - 2`.)
* H2: for such `p` with `2 ^ p - 1` composite, some prime factor `q` has `q ≢ 1 (mod p ^ 2)`.
  (If every prime factor were `≡ 1 (mod p ^ 2)`, `2` would be a `p`-th power modulo every prime
  power factor, hence modulo `2 ^ p - 1`.)
So each hypothesis is equivalent to the question on its range of exponents.
-/

namespace OMA.R_mo_111422_R1

/-- A Wieferich prime above `200000` is not the exponent of a Mersenne prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 200000 < p → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ (2 ^ p - 1).Prime

/-- For a Wieferich prime `p` above `200000` with `2 ^ p - 1` composite, some prime factor `q` of
`2 ^ p - 1` has `q ≢ 1 (mod p ^ 2)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 200000 < p → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ (2 ^ p - 1).Prime →
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 1 ∧ ¬ p ^ 2 ∣ q - 1

/-- `2 ^ p - 1` is odd. -/
lemma not_two_dvd {p : ℕ} (hp : p ≠ 0) : ¬ 2 ∣ 2 ^ p - 1 := by
  have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  omega

/-- If `x ^ p = 2` modulo `2 ^ p - 1`, every prime factor `q` of `2 ^ p - 1` has
`p ^ 2 ∣ q - 1`. -/
lemma pow_sq_dvd {p : ℕ} (hp : p.Prime) {x : ZMod (2 ^ p - 1)} (hx : x ^ p = 2)
    {q : ℕ} (hq : q.Prime) (hqd : q ∣ 2 ^ p - 1) : p ^ 2 ∣ q - 1 := by
  have := Fact.mk hq
  have := Fact.mk hp
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact not_two_dvd hp.ne_zero hqd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  set y : ZMod q := ZMod.castHom hqd (ZMod q) x with hydef
  have hy : y ^ p = 2 := by
    have h := congrArg (ZMod.castHom hqd (ZMod q)) hx
    rw [map_pow, map_ofNat] at h
    exact h
  have h2p : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have h21 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by exact_mod_cast h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      at h'
    omega
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hord : orderOf y = p ^ 2 := by
    have h := orderOf_eq_prime_pow (p := p) (n := 1) (x := y) ?_ ?_
    · simpa using h
    · rw [pow_one, hy]
      exact h21
    · rw [pow_succ, pow_one, pow_mul, hy, h2p]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hy
    exact h20 hy.symm
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hy0

/-- A positive number whose prime factors are all `≡ 1 (mod m)` is `≡ 1 (mod m)`. -/
lemma modEq_one_of_primeFactors (m : ℕ) :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → m ∣ q - 1) → n ≡ 1 [MOD m] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hfac
    by_cases h1 : n = 1
    · subst h1
      rfl
    · have hq : n.minFac.Prime := Nat.minFac_prime h1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h
          omega
        · exact h
      have hklt : k < n := by
        have := hq.two_le
        nlinarith
      have hkfac : ∀ r : ℕ, r.Prime → r ∣ k → m ∣ r - 1 := fun r hr hrk =>
        hfac r hr (hk ▸ Dvd.dvd.mul_left hrk _)
      have hkmod := ih k hklt hk0 hkfac
      have hqmod : n.minFac ≡ 1 [MOD m] :=
        ((Nat.modEq_iff_dvd' hq.one_le).2 (hfac _ hq (Nat.minFac_dvd n))).symm
      rw [hk]
      simpa using hqmod.mul hkmod

/-- Reading off one block of the search: `a + 2 * i` is `1093`, `3511`, or not Wieferich. -/
lemma of_all {a w : ℕ}
    (h : ((List.range' a w 2).all fun n =>
      n == 1093 || n == 3511 || 2 ^ (n - 1) % n ^ 2 != 1) = true)
    (i : ℕ) (hi : i < w) :
    a + 2 * i = 1093 ∨ a + 2 * i = 3511 ∨
      2 ^ (a + 2 * i - 1) % (a + 2 * i) ^ 2 ≠ 1 := by
  have hm : a + 2 * i ∈ List.range' a w 2 := List.mem_range'.2 ⟨i, hi, rfl⟩
  have := List.all_eq_true.1 h _ hm
  simpa [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, or_assoc] using this

set_option maxRecDepth 100000 in
/-- Search block 0: the odd numbers from `3` to `20001`. -/
lemma block0 : ∀ i < 10000,
    3 + 2 * i = 1093 ∨ 3 + 2 * i = 3511 ∨
      2 ^ (3 + 2 * i - 1) % (3 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 1: the odd numbers from `20003` to `40001`. -/
lemma block1 : ∀ i < 10000,
    20003 + 2 * i = 1093 ∨ 20003 + 2 * i = 3511 ∨
      2 ^ (20003 + 2 * i - 1) % (20003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 2: the odd numbers from `40003` to `60001`. -/
lemma block2 : ∀ i < 10000,
    40003 + 2 * i = 1093 ∨ 40003 + 2 * i = 3511 ∨
      2 ^ (40003 + 2 * i - 1) % (40003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 3: the odd numbers from `60003` to `80001`. -/
lemma block3 : ∀ i < 10000,
    60003 + 2 * i = 1093 ∨ 60003 + 2 * i = 3511 ∨
      2 ^ (60003 + 2 * i - 1) % (60003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 4: the odd numbers from `80003` to `100001`. -/
lemma block4 : ∀ i < 10000,
    80003 + 2 * i = 1093 ∨ 80003 + 2 * i = 3511 ∨
      2 ^ (80003 + 2 * i - 1) % (80003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 5: the odd numbers from `100003` to `120001`. -/
lemma block5 : ∀ i < 10000,
    100003 + 2 * i = 1093 ∨ 100003 + 2 * i = 3511 ∨
      2 ^ (100003 + 2 * i - 1) % (100003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 6: the odd numbers from `120003` to `140001`. -/
lemma block6 : ∀ i < 10000,
    120003 + 2 * i = 1093 ∨ 120003 + 2 * i = 3511 ∨
      2 ^ (120003 + 2 * i - 1) % (120003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 7: the odd numbers from `140003` to `160001`. -/
lemma block7 : ∀ i < 10000,
    140003 + 2 * i = 1093 ∨ 140003 + 2 * i = 3511 ∨
      2 ^ (140003 + 2 * i - 1) % (140003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 8: the odd numbers from `160003` to `180001`. -/
lemma block8 : ∀ i < 10000,
    160003 + 2 * i = 1093 ∨ 160003 + 2 * i = 3511 ∨
      2 ^ (160003 + 2 * i - 1) % (160003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Search block 9: the odd numbers from `180003` to `200001`. -/
lemma block9 : ∀ i < 10000,
    180003 + 2 * i = 1093 ∨ 180003 + 2 * i = 3511 ∨
      2 ^ (180003 + 2 * i - 1) % (180003 + 2 * i) ^ 2 ≠ 1 :=
  of_all (by decide +kernel)

/-- The odd numbers from `3` to `200001`. -/
lemma all_small : ∀ i < 100000,
    3 + 2 * i = 1093 ∨ 3 + 2 * i = 3511 ∨
      2 ^ (3 + 2 * i - 1) % (3 + 2 * i) ^ 2 ≠ 1 := by
  intro i hi
  by_cases h0 : i < 10000
  · exact block0 i h0
  by_cases h1 : i < 20000
  · have := block1 (i - 10000) (by omega)
    rwa [show 20003 + 2 * (i - 10000) = 3 + 2 * i by omega] at this
  by_cases h2 : i < 30000
  · have := block2 (i - 20000) (by omega)
    rwa [show 40003 + 2 * (i - 20000) = 3 + 2 * i by omega] at this
  by_cases h3 : i < 40000
  · have := block3 (i - 30000) (by omega)
    rwa [show 60003 + 2 * (i - 30000) = 3 + 2 * i by omega] at this
  by_cases h4 : i < 50000
  · have := block4 (i - 40000) (by omega)
    rwa [show 80003 + 2 * (i - 40000) = 3 + 2 * i by omega] at this
  by_cases h5 : i < 60000
  · have := block5 (i - 50000) (by omega)
    rwa [show 100003 + 2 * (i - 50000) = 3 + 2 * i by omega] at this
  by_cases h6 : i < 70000
  · have := block6 (i - 60000) (by omega)
    rwa [show 120003 + 2 * (i - 60000) = 3 + 2 * i by omega] at this
  by_cases h7 : i < 80000
  · have := block7 (i - 70000) (by omega)
    rwa [show 140003 + 2 * (i - 70000) = 3 + 2 * i by omega] at this
  by_cases h8 : i < 90000
  · have := block8 (i - 80000) (by omega)
    rwa [show 160003 + 2 * (i - 80000) = 3 + 2 * i by omega] at this
  have := block9 (i - 90000) (by omega)
  rwa [show 180003 + 2 * (i - 90000) = 3 + 2 * i by omega] at this

/-- `1093` and `3511` are the only Wieferich primes below `200000`. -/
lemma no_small_wieferich {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h1 : p ≠ 1093) (h3 : p ≠ 3511)
    (hle : p ≤ 200000) : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  intro hW
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  have hk1 : 1 ≤ k := by
    have := hp.two_le
    omega
  have hs := all_small (k - 1) (by omega)
  rw [show 3 + 2 * (k - 1) = p by omega] at hs
  rcases hs with hs | hs | hs
  · exact h1 hs
  · exact h3 hs
  · apply hs
    have hm : 1 ≡ 2 ^ (p - 1) [MOD p ^ 2] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 hW
    have hp2 : 1 < p ^ 2 := by
      have := hp.two_le
      nlinarith
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt hp2] at hm
    exact hm.symm

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_111422.main := by
  intro h1 h2 p hp x hx
  have key : ∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → p ^ 2 ∣ q - 1 :=
    fun q hq hqd => pow_sq_dvd hp hx hq hqd
  -- The exponent `2`: the prime `3 = 2 ^ 2 - 1` has `4 ∤ 2`.
  by_cases e0 : p = 2
  · subst e0
    have := key 3 (by norm_num) (by norm_num)
    norm_num at this
  -- The two known Wieferich primes.
  by_cases e1 : p = 1093
  · subst e1
    have := key 43721 (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide))
    norm_num at this
  by_cases e2 : p = 3511
  · subst e2
    have := key 35111 (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide))
    norm_num at this
  -- Every other exponent is a Wieferich prime.
  have hM : 2 ^ p - 1 ≡ 1 [MOD p ^ 2] :=
    modEq_one_of_primeFactors (p ^ 2) (2 ^ p - 1)
      (by have := Nat.one_lt_two_pow hp.ne_zero; omega) key
  have hW : p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    have h1le : 1 ≤ 2 ^ p - 1 := by have := Nat.one_lt_two_pow hp.ne_zero; omega
    have hd : p ^ 2 ∣ (2 ^ p - 1) - 1 := (Nat.modEq_iff_dvd' h1le).1 hM.symm
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have hsplit : (2 ^ (k + 1) - 1) - 1 = 2 * (2 ^ k - 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    rw [hsplit] at hd
    have hodd : Nat.Coprime ((k + 1) ^ 2) 2 := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes hp Nat.prime_two).2 e0
    simpa using hodd.dvd_of_dvd_mul_left hd
  -- Exponents up to `200000` are settled by the search.
  by_cases hle : p ≤ 200000
  · exact no_small_wieferich hp e0 e1 e2 hle hW
  have hgt : 200000 < p := by omega
  by_cases hprime : (2 ^ p - 1).Prime
  · exact h1 p hp hgt hW hprime
  · obtain ⟨q, hq, hqd, hnd⟩ := h2 p hp hgt hW hprime
    exact hnd (key q hq hqd)

end OMA.R_mo_111422_R1
