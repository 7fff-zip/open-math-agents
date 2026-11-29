import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H2
-- Credit: @przygodaas-cyber
-- uses note #266531
-- uses note #267199
-- uses note #333776

/-!
# Sharp kernel cardinality window, eighth-power F6 constraints, and uniform seed cutoff

In this branch `a = padicValNat 2 n` satisfies `a % 128 = 64` and `a.Coprime 139035`
(`139035 = 3 * 5 * 13 * 23 * 31`), and `274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n`.

We establish five unconditional facts and split on whether `S.card = 3` or `4 ≤ S.card`:
1. `Q = 67280421310721` (the large prime factor of `F_6 = 2^64 + 1`) is prime (certified by a
   Lucas primality chain) and belongs to `S`, eliminating `S.card = 2` via `hthick`.
2. Sharp cardinality upper bound `S.card ≤ 44` (incorporating @OriRune's induction comparison
   from note #333776, which is sharp for the two product inequalities).
3. Forced eighth-power divisibility on the F6 primes: `67280421310721 ^ 8 ∣ n` (via forbidden
   primes `109, 13, 17`) and `274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n` (via `5, 109, 313` for `137089`,
   and `137089, 5, 2617` for `274177`, where `2617 ∉ S` by `card_factor_bound` and `2617 ∉ P`
   since `11 ∣ 2617 + 1`).
4. Uniform seed-prime cutoff `40193 ≤ p` for every prime `p ∣ 2^a + 1` (incorporating @OriRune's
   certificate from note #266531 and @Narden91's `ord_two_dvd_seed` from PR #42179).
5. Splitting on `S.card = 3` (`H1`) versus `4 ≤ S.card ≤ 44` (`H2`): in `H1`, `S = {x, r, Q}`
   with sharp non-seed intervals `3188 ≤ x ≤ 27508` for `r = 274177` and `3225 ≤ x ≤ 30577` for
   `r = 137089` (notes #267199 and #333776), so `¬ x ∣ 2^a + 1`; in `H2`, every `z ∈ S`
   satisfies `3676 ≤ z` by `card_factor_bound`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1

namespace KernelBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.SeedSieve

-- Section 1: Lucas primality certification for Q = 67280421310721.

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

set_option maxRecDepth 20000 in
private theorem prime_16657 : Nat.Prime 16657 := by
  apply prime_of_cert 16657 5 [2, 2, 2, 2, 3, 347] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 20000 in
private theorem prime_166571 : Nat.Prime 166571 := by
  apply prime_of_cert 166571 2 [2, 5, 16657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_16657

set_option maxRecDepth 20000 in
private theorem prime_2998279 : Nat.Prime 2998279 := by
  apply prime_of_cert 2998279 3 [2, 3, 3, 166571] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_166571

set_option maxRecDepth 20000 in
theorem prime_Q : Nat.Prime 67280421310721 := by
  apply prime_of_cert 67280421310721 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 373, 2998279]
    (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2998279

set_option maxRecDepth 20000 in
theorem prime_2617 : Nat.Prime 2617 := by
  apply prime_of_cert 2617 5 [2, 2, 2, 3, 109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 20000 in
theorem prime_137089 : Nat.Prime 137089 := by
  apply prime_of_cert 137089 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 20000 in
theorem prime_274177 : Nat.Prime 274177 := by
  apply prime_of_cert 274177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

-- Section 2: Cardinality bounds 3 <= S.card <= 44 (card_le_44 from @OriRune, note #333776).

theorem Q_mem_S {a : ℕ} {S : Finset ℕ} (ha : a % 128 = 64)
    (hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S) :
    67280421310721 ∈ S := by
  have hF6 : 2 ^ 64 + 1 ∣ 2 ^ a + 1 := by
    simpa only [pow_one] using seed_factor ha (by decide : Odd 1) (one_dvd a)
  have hQF6 : 67280421310721 ∣ 2 ^ 64 + 1 := by decide
  exact hroot 67280421310721 prime_Q (by decide) (by decide) (hQF6.trans hF6) (by decide)

theorem three_le_card {S : Finset ℕ} {r : ℕ}
    (hQ : 67280421310721 ∈ S) (hr : r ∈ S) (hr_ge : 137089 ≤ r) (hr3 : r % 3 = 1)
    (hthick : (5001 : ℚ) / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    3 ≤ S.card := by
  have hrQ : r ≠ 67280421310721 := by omega
  have hsub : ({r, 67280421310721} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hr, hQ⟩
  have hcard2 : ({r, 67280421310721} : Finset ℕ).card = 2 := by
    simp [Finset.card_insert_of_notMem, hrQ]
  have hge2 : 2 ≤ S.card := hcard2 ▸ Finset.card_le_card hsub
  by_contra hlt
  have hSeq : ({r, 67280421310721} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← hSeq, Finset.prod_pair hrQ] at hthick
  have hrq : (137089 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_ge
  have h1 : (5 : ℚ) / (r : ℚ) ≤ 5 / 137089 :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num : (0 : ℚ) < 137089) hrq
  have hbd : (1 + 5 / (r : ℚ)) * (1 + 5 / (67280421310721 : ℚ)) ≤
      (1 + (5 : ℚ) / 137089) * (1 + 5 / 67280421310721) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have hnum : (1 + (5 : ℚ) / 137089) * (1 + 5 / 67280421310721) ≤ 5001 / 5000 := by norm_num
  linarith

private lemma product_compare (S : Finset ℕ) (f g : ℕ → ℚ)
    (hone : ∀ z ∈ S, 1 ≤ f z)
    (hpoint : ∀ z ∈ S, 1 + (48 / 5 : ℚ) * (f z - 1) ≤ g z) :
    1 + (48 / 5 : ℚ) * ((∏ z ∈ S, f z) - 1) ≤ ∏ z ∈ S, g z := by
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert a S ha ih =>
    have fa := hone a (Finset.mem_insert_self a S)
    have ga := hpoint a (Finset.mem_insert_self a S)
    have hf : ∀ z ∈ S, 1 ≤ f z := fun z hz => hone z (Finset.mem_insert_of_mem hz)
    have hg : ∀ z ∈ S, 1 + (48 / 5 : ℚ) * (f z - 1) ≤ g z :=
      fun z hz => hpoint z (Finset.mem_insert_of_mem hz)
    have ind := ih hf hg
    have pf : 1 ≤ ∏ z ∈ S, f z := Finset.one_le_prod hf
    have m := mul_le_mul ga ind (by linarith : 0 ≤ 1 + (48 / 5 : ℚ) * ((∏ z ∈ S, f z) - 1))
      (by linarith : 0 ≤ g a)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr fa) (sub_nonneg.mpr pf)]

theorem card_le_44 {S : Finset ℕ}
    (large : ∀ z ∈ S, S.card + 3 ≤ z)
    (thin : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (thick : (5001 : ℚ) / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 44 := by
  by_contra! hc
  have hb : (45 : ℚ) ≤ S.card := by exact_mod_cast (show 45 ≤ S.card by omega)
  have cmp := product_compare S (fun z => 1 + 5 / (z : ℚ))
    (fun z => (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))))
    (by intro z _; exact le_add_of_nonneg_right (by positivity))
    (by
      intro z hz
      have hz' : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast large z hz
      have den : 0 < (z : ℚ) - 2 - S.card := by linarith
      have pos : 0 < (z : ℚ) := by linarith
      apply (le_div_iff₀ den).mpr
      field_simp [pos.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) pos.le])
  linarith

-- Section 3: Forced eighth-power divisibility on the F6 primes.

theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, Nat.add_comm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩)

theorem double_exp {e p d q k : ℕ} (hc : p ^ e + 1 ∣ d) (hmiss : ¬ q ∣ d)
    (hedge : q ∣ p ^ k + 1) (hk : k ∣ e) : 2 * k ∣ e := by
  obtain ⟨t, rfl⟩ := hk
  by_cases ht : Even t
  · obtain ⟨v, hv⟩ := ht
    exact ⟨v, by rw [hv]; ring⟩
  · have ho := (Nat.not_even_iff_odd.mp ht).nat_add_dvd_pow_add_pow (p ^ k) 1
    rw [one_pow, ← pow_mul] at ho
    exact (hmiss (hedge.trans (ho.trans hc))).elim

theorem dvd_pow_add_one_of_mod {q p k : ℕ} (h : q ∣ (p % q) ^ k + 1) : q ∣ p ^ k + 1 := by
  have hm : p ^ k + 1 ≡ (p % q) ^ k + 1 [MOD q] :=
    ((Nat.mod_modEq p q).symm.pow k).add_right 1
  exact (hm.dvd_iff dvd_rfl).mpr h

theorem kernel_rules {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlarge : ∀ z ∈ S, 128 ≤ z) (h2 : 2 ∣ n) (h19 : 19 ∣ n) :
    (∀ z ∈ S, ¬ 5 ∣ z ^ n.factorization z + 1) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ∉ S →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ q + 1 → r ∣ n) ∧
    (137089 ∣ n → 137089 ∈ S) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun he =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance hn h2 hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S)
  set M := (n.primeFactors.erase 2).filter (fun r => r ∈ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ ∏ z ∈ M, z ^ n.factorization z → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨h1, hzS⟩ := Finset.mem_filter.mp hz
    have hzp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1)
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzS
  have hmemP : ∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S := fun q => by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hq2, hqp, hqn, _⟩, hqS⟩ => ⟨hqp, hq2, hqn, hqS⟩,
      fun ⟨hqp, hq2, hqn, hqS⟩ => ⟨⟨hq2, hqp, hqn, hn0⟩, hqS⟩⟩
  have hsmall : ∀ {q : ℕ}, q < 128 → q ∉ S := fun hq h => Nat.not_le.mpr hq (hlarge _ h)
  have h19P : 19 ∈ P := (hmemP 19).mpr ⟨by decide, by decide, h19, hsmall (by decide)⟩
  obtain ⟨hchild, _, hunique, _, _, _, _, hK'_disj⟩ := facts hP hK E
  refine ⟨?_, ?_, ?_⟩
  · intro z hz h5
    obtain ⟨hzp, hz2, hz2n⟩ := (hS z).mp hz
    have hzn : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hz2n
    have hzM : z ∈ M := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hz2, Nat.mem_primeFactors.mpr ⟨hzp, hzn, hn0⟩⟩, hz⟩
    have h5K' : 5 ∣ ∏ w ∈ M, (1 + w ^ n.factorization w) :=
      (by simpa only [Nat.add_comm] using h5 : 5 ∣ 1 + z ^ n.factorization z).trans
        (Finset.dvd_prod_of_mem _ hzM)
    exact hK'_disj 5 (by decide) (by decide) (hsmall (by decide)) h5K' 19 h19P (by decide)
  · intro q hqp hq2 hqn hqS r hrp hr2 hrS hrq
    have hqP : q ∈ P := (hmemP q).mpr ⟨hqp, hq2, hqn, hqS⟩
    exact ((hmemP r).mp (hchild r hrp hr2 hrS q hqP hrq)).2.2.1
  · intro h137n
    by_contra h137S
    have h137P : 137089 ∈ P := (hmemP 137089).mpr ⟨prime_137089, by decide, h137n, h137S⟩
    have heq := hunique 5 (by decide) (by decide) (hsmall (by decide))
      137089 h137P 19 h19P (by decide) (by decide)
    omega

theorem miss_small {n q : ℕ}
    (hlist : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hq : q.Prime) (hlt : q < 2100)
    (hbad : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607) :
    ¬ q ∣ 2 * n := by
  intro h
  have hqn := (hq.dvd_mul.mp h).resolve_left
    (fun h2 => hbad.1 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hq.ne_one))
  have := hlist q hq hqn hlt
  omega

theorem Q_pow8_dvd {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlist : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hQ : 67280421310721 ∈ S) :
    67280421310721 ^ 8 ∣ n := by
  have hQn : 67280421310721 ∣ n :=
    (dvd_pow_self 67280421310721 (by decide : 2 ≠ 0)).trans ((hS _).mp hQ).2.2
  have hc := component_dvd hn prime_Q hQn
  have m2 := double_exp hc (miss_small (q := 109) hlist (by norm_num) (by decide) (by decide))
    (k := 1) (dvd_pow_add_one_of_mod (by decide)) (one_dvd _)
  have m4 := double_exp hc (miss_small (q := 13) hlist (by norm_num) (by decide) (by decide))
    (k := 2) (dvd_pow_add_one_of_mod (by decide)) m2
  have m8 := double_exp hc (miss_small (q := 17) hlist (by norm_num) (by decide) (by decide))
    (k := 4) (dvd_pow_add_one_of_mod (by decide)) m4
  exact (prime_Q.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (Nat.le_of_dvd (prime_Q.factorization_pos_of_dvd hn.2.ne' hQn) m8)

theorem f6_alt_pow8_dvd {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h2 : 2 ∣ n) (h19 : 19 ∣ n)
    (hlist : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hcard : 2 ≤ S.card)
    (hF : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) :
    274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n := by
  obtain ⟨hno5, hchild, h137S_of_dvd⟩ := kernel_rules hn hS (fun z hz => (hadm z hz).1) h2 h19
  by_cases h137 : 137089 ^ 2 ∣ n
  · right
    have h137S : 137089 ∈ S := (hS 137089).mpr ⟨prime_137089, by decide, h137⟩
    have h137n : 137089 ∣ n := (dvd_pow_self 137089 (by decide : 2 ≠ 0)).trans h137
    have hc := component_dvd hn prime_137089 h137n
    have m2 := double_exp dvd_rfl (hno5 137089 h137S)
      (k := 1) (dvd_pow_add_one_of_mod (by decide)) (one_dvd _)
    have m4 := double_exp hc (miss_small (q := 109) hlist (by norm_num) (by decide) (by decide))
      (k := 2) (dvd_pow_add_one_of_mod (by decide)) m2
    have m8 := double_exp hc (miss_small (q := 313) hlist (by norm_num) (by decide) (by decide))
      (k := 4) (dvd_pow_add_one_of_mod (by decide)) m4
    exact (prime_137089.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (Nat.le_of_dvd (prime_137089.factorization_pos_of_dvd hn.2.ne' h137n) m8)
  · left
    have h274 : 274177 ^ 2 ∣ n := hF.resolve_right h137
    have h274S : 274177 ∈ S := (hS 274177).mpr ⟨prime_274177, by decide, h274⟩
    have h274n : 274177 ∣ n := (dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans h274
    have hc := component_dvd hn prime_274177 h274n
    have hmiss137 : ¬ 137089 ∣ 2 * n := by
      intro h
      have h137n := (prime_137089.dvd_mul.mp h).resolve_left (by decide)
      exact h137 ((hS 137089).mp (h137S_of_dvd h137n)).2.2
    have hmiss2617 : ¬ 2617 ∣ 2 * n := by
      intro h
      have h2617n := (prime_2617.dvd_mul.mp h).resolve_left (by decide)
      by_cases h2617S : 2617 ∈ S
      · have hle1 : S.card ≤ 1 :=
          (card_factor_bound h2617S (fun w hw => (hadm w hw).2) hprod).trans (by decide)
        exact (by decide : ¬ 2 ≤ 1) (hcard.trans hle1)
      · have h11notS : 11 ∉ S := fun h11 => (by decide : ¬ 128 ≤ 11) (hadm 11 h11).1
        have h11n := hchild 2617 prime_2617 (by decide) h2617n h2617S
          11 (by decide) (by decide) h11notS (by decide)
        have h11 := hlist 11 (by decide) h11n (by decide)
        norm_num at h11
    have m2 := double_exp hc hmiss137
      (k := 1) (dvd_pow_add_one_of_mod (by decide)) (one_dvd _)
    have m4 := double_exp dvd_rfl (hno5 274177 h274S)
      (k := 2) (dvd_pow_add_one_of_mod (by decide)) m2
    have m8 := double_exp hc hmiss2617
      (k := 4) (dvd_pow_add_one_of_mod (by decide)) m4
    exact (prime_274177.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (Nat.le_of_dvd (prime_274177.factorization_pos_of_dvd hn.2.ne' h274n) m8)

-- Section 4: Uniform seed-prime cutoff (>= 40193) and sharp three-member intervals.
-- ord_two_dvd_seed follows @Narden91 (PR #42179); small_table, least_seed, and third_interval
-- incorporate @OriRune's notes #266531, #267199, and #333776.

theorem ord_two_dvd_seed {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hdvd : p ∣ 2 ^ a + 1) :
    ∃ d : ℕ, orderOf (2 : ZMod p) = 2 * d ∧ d ∣ a ∧ Odd (a / d) ∧
      2 * d ∣ p - 1 ∧ p ∣ 2 ^ d + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd2).symm
  have hpow_neg : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    linear_combination hz
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    exact h2ne0 (by linear_combination -h)
  have hpow2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_neg]
    norm_num
  set d₀ : ℕ := orderOf (2 : ZMod p)
  have hd₀_dvd_2a : d₀ ∣ 2 * a := orderOf_dvd_of_pow_eq_one hpow2a
  have hd₀_not_dvd_a : ¬ d₀ ∣ a := by
    intro h
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact hneg_ne (hpow_neg.symm.trans h1)
  have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd_2a (by omega)
  have hd₀_even : 2 ∣ d₀ := by
    by_contra hnot2
    have hcop : Nat.Coprime d₀ 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    exact hd₀_not_dvd_a (hcop.dvd_of_dvd_mul_left hd₀_dvd_2a)
  obtain ⟨d, hd_eq⟩ := hd₀_even
  have hd_pos : 0 < d := by omega
  have hd_dvd_a : d ∣ a := by
    rw [hd_eq] at hd₀_dvd_2a
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd₀_dvd_2a
  have hq_odd : Odd (a / d) := by
    by_contra hnotodd
    rw [Nat.not_odd_iff_even] at hnotodd
    obtain ⟨r, hr⟩ := hnotodd
    have hda : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd_a
    have hdiv : d₀ ∣ a := ⟨r, by rw [hd_eq, ← hda, hr]; ring⟩
    exact hd₀_not_dvd_a hdiv
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd₀_dvd_pm1 : d₀ ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hsq : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hd_eq]
    exact pow_orderOf_eq_one (2 : ZMod p)
  have h2d_neg : (2 : ZMod p) ^ d = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · have hdiv : d₀ ∣ d := orderOf_dvd_of_pow_eq_one h1
      have hle : d₀ ≤ d := Nat.le_of_dvd hd_pos hdiv
      omega
    · exact hneg
  have hp_dvd_2d : p ∣ 2 ^ d + 1 := by
    refine (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mp ?_
    push_cast
    linear_combination h2d_neg
  exact ⟨d, hd_eq, hd_dvd_a, hq_odd, hd_eq ▸ hd₀_dvd_pm1, hp_dvd_2d⟩

set_option maxRecDepth 12000 in
theorem pow2_add_one_not_dvd_of_mod (p e : ℕ) :
    let pow2 := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then 2 * (t * t) else t * t) % p)
    (pow2 e + 1) % p ≠ 0 → ¬ p ∣ 2 ^ e + 1 := by
  intro pow2 hne hd
  have cast_pow2 (n : ℕ) : (pow2 n : ZMod p) = (2 : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [pow2, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold pow2
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then 2 * (pow2 n * pow2 n) else pow2 n * pow2 n) % p : ℕ) : ZMod p) =
        (2 : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have hzero : ((pow2 e + 1 : ℕ) : ZMod p) = 0 := by
    have hz : ((2 ^ e + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz ⊢
    rw [cast_pow2]
    exact hz
  exact hne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hzero))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem small_table : ∀ i : Fin 314, i.val % 2 = 1 → i.val.Coprime 139035 →
    ∀ j : Fin (313 / i.val + 1), 0 < j.val →
      let p := 128 * i.val * j.val + 1
      let pow2 := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
        (fun b _ t => (if b then 2 * (t * t) else t * t) % p)
      (pow2 (64 * i.val) + 1) % p ≠ 0 := by decide +kernel

theorem least_seed {a p : ℕ} (ha : a % 128 = 64) (hc : a.Coprime 139035)
    (hp : p.Prime) (hseed : p ∣ 2 ^ a + 1) : 40193 ≤ p := by
  have ha0 : 0 < a := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := dvd_pow_self 2 ha0.ne'
    omega
  obtain ⟨d, _, hd, oddq, step, hpd⟩ := ord_two_dvd_seed hp hp2 ha0 hseed
  have muldiv := Nat.mul_div_cancel' hd
  have cop : (64 : ℕ).Coprime (a / d) := (oddq.coprime_two_right.pow_right 6).symm
  have h64 : 64 ∣ d * (a / d) := by rw [muldiv]; omega
  obtain ⟨k, hk⟩ := cop.dvd_of_dvd_mul_right h64
  have kd : k ∣ d := hk ▸ dvd_mul_left k 64
  have ko : k % 2 = 1 := by
    by_contra hh
    have ke : 2 ∣ k := by omega
    obtain ⟨v, hv⟩ := ke
    have bad : 128 ∣ a := ⟨v * (a / d), by
      calc a = d * (a / d) := muldiv.symm
        _ = 128 * (v * (a / d)) := by nth_rw 1 [hk]; nth_rw 1 [hv]; ring⟩
    omega
  obtain ⟨t, ht⟩ := step
  have identity : p = 128 * k * t + 1 := by
    have h' : 2 * d * t = 128 * k * t := by rw [hk]; ring
    have := hp.one_lt
    omega
  by_contra! hlt
  have kt : k * t ≤ 313 := by rw [identity, Nat.mul_assoc] at hlt; omega
  have kpos : 0 < k := by omega
  have tpos : 0 < t := by
    by_contra! hh
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.mul_zero, Nat.zero_add] at identity
    exact hp.ne_one identity
  have kl : k < 314 := by have := Nat.le_mul_of_pos_right k tpos; omega
  have tl : t < 313 / k + 1 := by
    have := (Nat.le_div_iff_mul_le kpos).mpr (by simpa [Nat.mul_comm] using kt : t * k ≤ 313)
    omega
  have hne := small_table ⟨k, kl⟩ ko (hc.coprime_dvd_left (kd.trans hd)) ⟨t, tl⟩ tpos
  exact pow2_add_one_not_dvd_of_mod p (64 * k) (by simpa only [identity] using hne)
    (by simpa only [hk] using hpd)

theorem third_interval {x b : ℕ} (hx : 128 ≤ x) (hb : b = 137089 ∨ b = 274177)
    (thin : (((x : ℚ) + 1) / ((x : ℚ) - 5)) * (((b : ℚ) + 1) / ((b : ℚ) - 5)) *
      (67280421310722 / 67280421310716) ≤ 2101 / 2097)
    (thick : (5001 : ℚ) / 5000 < (1 + 5 / (x : ℚ)) * (1 + 5 / (b : ℚ)) *
      (1 + 5 / 67280421310721)) :
    (b = 137089 ∧ 3225 ≤ x ∧ x ≤ 30577) ∨
    (b = 274177 ∧ 3188 ≤ x ∧ x ≤ 27508) := by
  have hq : (128 : ℚ) ≤ x := by exact_mod_cast hx
  have pos : (0 : ℚ) < x := by linarith
  have den : (0 : ℚ) < x - 5 := by linarith
  rcases hb with rfl | rfl
  · left
    refine ⟨rfl, ?_, ?_⟩
    · by_contra! h
      have h' : (x : ℚ) ≤ 3224 := by exact_mod_cast (show x ≤ 3224 by omega)
      norm_num at thin
      field_simp at thin
      linarith
    · by_contra! h
      have h' : (30578 : ℚ) ≤ x := by exact_mod_cast (show 30578 ≤ x by omega)
      norm_num at thick
      field_simp at thick
      linarith
  · right
    refine ⟨rfl, ?_, ?_⟩
    · by_contra! h
      have h' : (x : ℚ) ≤ 3187 := by exact_mod_cast (show x ≤ 3187 by omega)
      norm_num at thin
      field_simp at thin
      linarith
    · by_contra! h
      have h' : (27509 : ℚ) ≤ x := by exact_mod_cast (show 27509 ≤ x by omega)
      norm_num at thick
      field_simp at thick
      linarith

theorem card_three_branch {S : Finset ℕ} {a r : ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : (5001 : ℚ) / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hSprime : ∀ z ∈ S, z.Prime)
    (hseed_cut : ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → 40193 ≤ p)
    (hQ : 67280421310721 ∈ S) (hrS : r ∈ S) (hr_val : r = 137089 ∨ r = 274177)
    (hc3 : S.card = 3) :
    ∃ x ∈ S, ¬ x ∣ 2 ^ a + 1 ∧
      ((S = {x, 274177, 67280421310721} ∧ 3188 ≤ x ∧ x ≤ 27508) ∨
       (S = {x, 137089, 67280421310721} ∧ 3225 ≤ x ∧ x ≤ 30577)) := by
  have hrQ : r ≠ 67280421310721 := by rcases hr_val with rfl | rfl <;> decide
  have hsub2 : ({r, 67280421310721} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hrS, hQ⟩
  have hcard_diff : (S \ ({r, 67280421310721} : Finset ℕ)).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card hsub2
    rw [Finset.card_pair hrQ, hc3] at hsum
    exact Nat.add_right_cancel (m := 2) hsum
  obtain ⟨x, hx_diff⟩ := Finset.card_pos.mp (hcard_diff ▸ Nat.one_pos)
  obtain ⟨hxS, hx_not⟩ := Finset.mem_sdiff.mp hx_diff
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
  obtain ⟨hxr, hxQ⟩ := hx_not
  have hsub3 : ({x, r, 67280421310721} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hxS, hrS, hQ⟩
  have hcard3 : ({x, r, 67280421310721} : Finset ℕ).card = 3 := by
    simp [Finset.card_insert_of_notMem, hxr, hxQ, hrQ]
  have hSeq : ({x, r, 67280421310721} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le hsub3 (hc3.trans_le hcard3.ge)
  have hthin3 : (((x : ℚ) + 1) / ((x : ℚ) - 5)) * (((r : ℚ) + 1) / ((r : ℚ) - 5)) *
      (67280421310722 / 67280421310716) ≤ 2101 / 2097 := by
    have h := hprod
    rw [hc3] at h
    rw [← hSeq, Finset.prod_insert (by simp [hxr, hxQ]), Finset.prod_pair hrQ] at h
    have h1 : ((x : ℚ) - 2 - ((3 : ℕ) : ℚ)) = (x : ℚ) - 5 := by push_cast; ring
    have h2' : ((r : ℚ) - 2 - ((3 : ℕ) : ℚ)) = (r : ℚ) - 5 := by push_cast; ring
    have h3' : (((67280421310721 : ℕ) : ℚ) + 1) /
        (((67280421310721 : ℕ) : ℚ) - 2 - ((3 : ℕ) : ℚ)) =
        67280421310722 / 67280421310716 := by norm_num
    rw [h1, h2', h3', ← mul_assoc] at h
    exact h
  have hthick3 : (5001 : ℚ) / 5000 <
      (1 + 5 / (x : ℚ)) * (1 + 5 / (r : ℚ)) * (1 + 5 / 67280421310721) := by
    have h := hthick
    rw [← hSeq, Finset.prod_insert (by simp [hxr, hxQ]), Finset.prod_pair hrQ, ← mul_assoc] at h
    exact h
  have hint := third_interval (hadm x hxS).1 hr_val hthin3 hthick3
  have hx_le : x ≤ 30577 := by
    rcases hint with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact h
    · exact h.trans (by decide)
  have hx_noseed : ¬ x ∣ 2 ^ a + 1 := fun hxd =>
    (Nat.not_le.mpr (hx_le.trans_lt (by decide))) (hseed_cut x (hSprime x hxS) hxd)
  refine ⟨x, hxS, hx_noseed, ?_⟩
  rcases hint with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · exact Or.inr ⟨hSeq.symm, hlo, hhi⟩
  · exact Or.inl ⟨hSeq.symm, hlo, hhi⟩

private theorem min_mem_of_card_ge_four {c z : ℕ}
    (h4 : 4 ≤ c) (hbd : c ≤ (4 * z - 6299) / 2101) : 3676 ≤ z := by
  omega

end KernelBounds

/-- Three-member kernel branch: S = {x, r, 67280421310721} with sharp non-seed intervals
3188 <= x <= 27508 (for r = 274177) or 3225 <= x <= 30577 (for r = 137089),
eighth-power divisibility on the F6 primes, and uniform seed cutoff p >= 40193. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    (padicValNat 2 n).Coprime 139035 →
    S.card = 3 →
    67280421310721 ^ 8 ∣ n →
    (274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → 40193 ≤ p) →
    (∃ x ∈ S, ¬ x ∣ 2 ^ padicValNat 2 n + 1 ∧
      ((S = {x, 274177, 67280421310721} ∧ 3188 ≤ x ∧ x ≤ 27508) ∨
       (S = {x, 137089, 67280421310721} ∧ 3225 ≤ x ∧ x ≤ 30577))) →
    padicValNat 2 n ≤ A

/-- Multi-member kernel branch: sharp cardinality window 4 <= S.card <= 44 with every kernel
prime at least 3676, eighth-power divisibility on the F6 primes, and uniform seed cutoff >= 40193. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    (padicValNat 2 n).Coprime 139035 →
    4 ≤ S.card → S.card ≤ 44 →
    (∀ z ∈ S, 3676 ≤ z) →
    67280421310721 ^ 8 ∣ n →
    (274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → 40193 ≤ p) →
    padicValNat 2 n ≤ A

open KernelBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.SeedSieve

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hlist h223 h607 h48
    hthick hcard ha hF hcop
  have bound₁ := hA₁ n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hlist
    h223 h607 h48 hthick hcard ha hF hcop
  have bound₂ := hA₂ n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hlist
    h223 h607 h48 hthick hcard ha hF hcop
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  obtain ⟨_, hroot⟩ := seed_facts hn hS (fun z hz => (hadm z hz).1) h2 h5
  have hQ : 67280421310721 ∈ S := Q_mem_S ha hroot
  have hQ8 : 67280421310721 ^ 8 ∣ n := Q_pow8_dvd hn hS hlist hQ
  have hF8 : 274177 ^ 8 ∣ n ∨ 137089 ^ 8 ∣ n :=
    f6_alt_pow8_dvd hn hS hadm hprod h2 h19 hlist hcard hF
  have hseed_cut : ∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → 40193 ≤ p :=
    fun p hp hd => least_seed ha hcop hp hd
  obtain ⟨r, hrS, hr_ge, hr3, hr_val⟩ :
      ∃ r ∈ S, 137089 ≤ r ∧ r % 3 = 1 ∧ (r = 137089 ∨ r = 274177) := by
    rcases hF with h | h
    · exact ⟨274177, (hS _).mpr ⟨prime_274177, by decide, h⟩, by decide, by decide, Or.inr rfl⟩
    · exact ⟨137089, (hS _).mpr ⟨prime_137089, by decide, h⟩, by decide, by decide, Or.inl rfl⟩
  have hge3 : 3 ≤ S.card := three_le_card hQ hrS hr_ge hr3 hthick
  have hle44 : S.card ≤ 44 := card_le_44 (fun z hz => (hadm z hz).2) hprod hthick
  by_cases hc3 : S.card = 3
  · have h3branch := card_three_branch hadm hprod hthick (fun z hz => ((hS z).mp hz).1)
      hseed_cut hQ hrS hr_val hc3
    exact (bound₁ hc3 hQ8 hF8 hseed_cut h3branch).trans (le_max_left _ _)
  · have hge4 : 4 ≤ S.card := Nat.succ_le_of_lt (lt_of_le_of_ne hge3 (Ne.symm hc3))
    have hminz : ∀ z ∈ S, 3676 ≤ z := fun z hz =>
      min_mem_of_card_ge_four hge4 (card_factor_bound hz (fun w hw => (hadm w hw).2) hprod)
    exact (bound₂ hge4 hle44 hminz hQ8 hF8 hseed_cut).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1
