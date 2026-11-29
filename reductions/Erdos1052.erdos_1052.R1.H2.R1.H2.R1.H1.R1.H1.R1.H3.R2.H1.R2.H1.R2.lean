import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2

/-!
Let a be the exponent of 2 in the unitary perfect number. The factor 73 is
excluded. Among 17, 31 and 109 at most one divides a. Each divisor would force a distinct repeated
odd prime. Two such primes, together with 65537, violate the admissibility
product. The proof also bounds the total number of repeated odd primes in
each surviving divisibility class. If 31 divides a then 251969 is forced as
well. If 109 divides a, 175418497 and at least one of 627841 and 313921
are forced. The three remaining divisibility classes are incompatible with the six
Fermat successors in the sibling reduction ending in H3.R1.H1.R1.

To exclude 73, use the Cunningham base 2+ table at exponent 1168.
The kernel verifies the displayed divisors, a Lucas certificate for
1137948235396559809, and the small-factor sieve for a large factor
congruent to 2 modulo 3. The Graham path bound is adapted from
@drdedge's sibling reduction H3.R1.H1.R3. At a kernel prime floor of
4000 the required discounted sum exceeds 171/1000000; the four
forced primes and the cardinality cap give the opposite inequality.
Factor source: https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt

The two residual questions ask for a uniform bound on a in the zero-divisor
and single-divisor cases. The removal of the auxiliary parameter r follows
the observation of @Value-DD in note 233173.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (∀ u ∈ S, u ≤ 5953 → ∀ v ∈ S, v ≤ 7447 → u = v) →
    (¬ 73 ∣ padicValNat 2 n) →
    (({17,31,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)).card = 0 →
    padicValNat 2 n ≤ A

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (∀ u ∈ S, u ≤ 5953 → ∀ v ∈ S, v ≤ 7447 → u = v) →
    (¬ 73 ∣ padicValNat 2 n) →
    (({17,31,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)).card = 1 →
    (17 ∣ padicValNat 2 n → 5441 ∈ S ∧ S.card ≤ 6) →
    (31 ∣ padicValNat 2 n → 5953 ∈ S ∧ 251969 ∈ S ∧ S.card ≤ 7) →
    (109 ∣ padicValNat 2 n → 6977 ∈ S ∧ 175418497 ∈ S ∧ (627841 ∈ S ∨ 313921 ∈ S) ∧ S.card ≤ 9) →
    (¬ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S) →
    padicValNat 2 n ≤ A

theorem gap {S : Finset ℕ} {u v : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hu : u ∈ S) (hv : v ∈ S) (hF : 65537 ∈ S)
    (huv : u ≠ v) (uSmall : u ≤ 5953) (vSmall : v ≤ 7447) : False := by
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)
  have uF : u ≠ 65537 := by omega
  have vF : v ≠ 65537 := by omega
  have subset : ({u, v, 65537} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hu, hv, hF]
  have card := Finset.card_le_card subset
  simp [huv, uF, vF] at card
  have cardQ : (3 : ℚ) ≤ S.card := by exact_mod_cast card
  have denom (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (one_le_div (denom z hz)).mpr
    linarith
  have lower (z b : ℕ) (hz : z ∈ S) (hb : 5 < b) (hzb : z ≤ b) :
      1 + 6 / ((b : ℚ) - 5) ≤ f z := by
    have hzbQ : (z : ℚ) ≤ b := by exact_mod_cast hzb
    have hd := denom z hz
    calc
      1 + 6 / ((b : ℚ) - 5) ≤ 1 + 6 / ((z : ℚ) - 2 - S.card) := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 6) hd
          (show (z : ℚ) - 2 - S.card ≤ b - 5 by linarith)
        linarith
      _ ≤ 1 + (3 + (S.card : ℚ)) / ((z : ℚ) - 2 - S.card) := by
        gcongr
        linarith
      _ = f z := by dsimp [f]; field_simp; ring
  have subprod : ∏ z ∈ ({u,v,65537} : Finset ℕ), f z ≤ ∏ z ∈ S, f z :=
    Finset.prod_le_prod_of_subset_of_one_le subset
      (fun z hz => (zero_le_one.trans (one z (subset hz))))
      (fun z hz _ => one z hz)
  simp [huv, uF, vF] at subprod
  have h1 := lower u 5953 hu (by decide) uSmall
  have h2 := lower v 7447 hv (by decide) vSmall
  have h3 := lower 65537 65537 hF (by decide) (by rfl)
  have bound : (1 + 6 / (5953 - 5 : ℚ)) *
      ((1 + 6 / (7447 - 5 : ℚ)) * (1 + 6 / (65537 - 5 : ℚ))) ≤
      f u * (f v * f 65537) := by
    gcongr
    · simpa only [Nat.cast_ofNat] using h1
    · simpa only [Nat.cast_ofNat] using h2
    · simpa only [Nat.cast_ofNat] using h3
  have imposs := (bound.trans subprod).trans product
  norm_num at imposs

theorem lift_factor {a d p : ℕ} (ha : a % 32 = 16) (hc : d.Coprime 16)
    (hd : d ∣ a) (hp : p ∣ 2 ^ (16 * d) + 1) : p ∣ 2 ^ a + 1 := by
  let m := a / 32
  have he : a = 16 * (2 * m + 1) := by dsimp [m]; omega
  rw [he] at hd
  obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left hd
  have hodd : Odd (d * k) := hk ▸ (show Odd (2 * m + 1) from ⟨m, by omega⟩)
  have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (16 * d)) 1 (Nat.odd_mul.mp hodd).2
  rw [one_pow, ← pow_mul] at h
  rw [he, hk, ← Nat.mul_assoc]
  exact hp.trans h

set_option maxRecDepth 8000 in
theorem forced {a : ℕ} {S : Finset ℕ} (ha : a % 32 = 16)
    (force : ∀ (p q : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ a + 1 → q.Prime → q ≠ 2 →
        q < 1899 → q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ) → q ∣ p + 1 → p ∈ S) :
    (17 ∣ a → 5441 ∈ S) ∧ (31 ∣ a → 5953 ∈ S) ∧
    (73 ∣ a → 4673 ∈ S) ∧ (109 ∣ a → 6977 ∈ S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd
    exact force 5441 907 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    exact force 5953 13 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    exact force 4673 41 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    exact force 6977 1163 (by norm_num) (by decide)
      (lift_factor ha (by decide) hd (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem card_test {S : Finset ℕ} {p k : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hp : p ∈ S) (hF : 65537 ∈ S) (hne : p ≠ 65537)
    (test : 2101 / 2097 < (((p : ℚ) + 1) / (p - 2 - (k : ℚ))) *
      (65538 / (65537 - 2 - (k : ℚ)))) : S.card < k := by
  by_contra! hk
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)
  have hkQ : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have denom (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (one_le_div (denom z hz)).mpr
    linarith
  have low (z : ℕ) (hz : z ∈ S) : ((z : ℚ) + 1) / (z - 2 - (k : ℚ)) ≤ f z :=
    div_le_div_of_nonneg_left (by positivity) (denom z hz) (by linarith)
  have subset : ({p, 65537} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hF]
  have mul := Finset.prod_le_prod_of_subset_of_one_le (f := f) subset
    (fun z hz => zero_le_one.trans (one z (subset hz))) (fun z hz _ => one z hz)
  simp [hne] at mul
  have lp := low p hp
  have lf := low 65537 hF
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at lf
  have dk : 0 < (65537 : ℚ) - 2 - k := by
    have h := denom 65537 hF
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have bound := mul_le_mul lp lf
    (by apply div_nonneg <;> linarith) (zero_le_one.trans (one p hp))
  exact test.not_ge (by convert (bound.trans mul).trans product using 1 <;> norm_num)

theorem exclusive {a : ℕ} {S : Finset ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hF : 65537 ∈ S)
    (h17 : 17 ∣ a → 5441 ∈ S) (h31 : 31 ∣ a → 5953 ∈ S)
    (h73 : 73 ∣ a → 4673 ∈ S) (h109 : 109 ∣ a → 6977 ∈ S) :
    (({17,31,73,109} : Finset ℕ).filter (fun d => d ∣ a)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi hj
  obtain ⟨hi, di⟩ := hi
  obtain ⟨hj, dj⟩ := hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> try rfl
  all_goals exfalso
  all_goals first
    | exact gap size product (h17 di) (h31 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 dj) (h31 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 di) (h73 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 dj) (h73 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 di) (h109 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h17 dj) (h109 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 di) (h73 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 dj) (h73 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 di) (h109 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h31 dj) (h109 di) hF (by decide) (by decide) (by decide)
    | exact gap size product (h73 di) (h109 dj) hF (by decide) (by decide) (by decide)
    | exact gap size product (h73 dj) (h109 di) hF (by decide) (by decide) (by decide)

set_option maxRecDepth 8000 in
theorem second_of_31 {a : ℕ} {S : Finset ℕ} (ha : a % 32 = 16)
    (force : ∀ (p q : ℕ), p.Prime → p ≠ 2 → p ∣ 2 ^ a + 1 → q.Prime → q ≠ 2 →
        q < 1899 → q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ) → q ∣ p + 1 → p ∈ S)
    (hd : 31 ∣ a) : 251969 ∈ S :=
  force 251969 37 (by norm_num) (by decide) (lift_factor ha (by decide) hd (by decide))
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem factors109 {a : ℕ} (ha : a % 32 = 16) (hd : 109 ∣ a) :
    Nat.Prime 175418497 ∧ Nat.Prime 627841 ∧ Nat.Prime 313921 ∧
    175418497 ∣ 2^a+1 ∧ 627841 ∣ 2^a+1 := by
  exact ⟨by norm_num, by norm_num, by norm_num,
    lift_factor ha (by decide) hd (by decide), lift_factor ha (by decide) hd (by decide)⟩

theorem subset_card_test {S T : Finset ℕ} {k : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (sub : T ⊆ S) (test : 2101 / 2097 < ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - k))) :
    S.card < k := by
  by_contra! hk
  let f (a z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - a)
  have hkQ : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have den (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast size z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f S.card z := by
    apply (one_le_div (den z hz)).mpr
    linarith
  have hlow : ∏ z ∈ T, f k z ≤ ∏ z ∈ T, f S.card z := by
    apply Finset.prod_le_prod
    · intro z hz
      have h := den z (sub hz)
      apply div_nonneg (by positivity) (by linarith)
    · intro z hz
      exact div_le_div_of_nonneg_left (by positivity) (den z (sub hz)) (by linarith)
  have hsub := Finset.prod_le_prod_of_subset_of_one_le (f := f S.card) sub
    (fun z hz => zero_le_one.trans (one z (sub hz))) (fun z hz _ => one z hz)
  exact test.not_ge ((hlow.trans hsub).trans product)

theorem fermat_six {a : ℕ} {S : Finset ℕ}
    (c17 : 17 ∣ a → 5441 ∈ S ∧ S.card ≤ 6)
    (c31 : 31 ∣ a → 5953 ∈ S ∧ 251969 ∈ S ∧ S.card ≤ 7)
    (c73 : 73 ∣ a → 4673 ∈ S ∧ S.card ≤ 5)
    (c109 : 109 ∣ a → 6977 ∈ S ∧ 175418497 ∈ S ∧ (627841 ∈ S ∨ 313921 ∈ S))
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (product : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hd : 17 ∣ a ∨ 31 ∣ a ∨ 73 ∣ a ∨ 109 ∣ a) :
    ¬ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
  intro subset
  let T : Finset ℕ := {65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}
  change T ⊆ S at subset
  have cardT : T.card = 6 := by decide
  have seven {p : ℕ} (hp : p ∈ S) (outside : p ∉ T) : 7 ≤ S.card := by
    have h := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hp,subset⟩)
    rwa [Finset.card_insert_of_notMem outside, cardT] at h
  rcases hd with h | h | h | h
  · obtain ⟨mem, small⟩ := c17 h
    have := seven mem (by decide)
    omega
  · obtain ⟨mem, mem', small⟩ := c31 h
    have sub : insert 5953 (insert 251969 T) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨mem, Finset.insert_subset_iff.mpr ⟨mem',subset⟩⟩
    have hcard := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (show 5953 ∉ insert 251969 T by decide),
      Finset.card_insert_of_notMem (show 251969 ∉ T by decide), cardT] at hcard
    omega
  · obtain ⟨mem, small⟩ := c73 h
    have := seven mem (by decide)
    omega
  · obtain ⟨m1,m2,either⟩ := c109 h
    have sub3 : ({6977,65537,4365089} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨m1, subset (by decide), subset (by decide)⟩
    have cap := subset_card_test (k := 9) size product sub3 (by norm_num [Finset.prod_insert])
    obtain ⟨p, mp, fresh⟩ : ∃ p ∈ S, p ∉ insert 6977 (insert 175418497 T) := by
      rcases either with h | h
      · exact ⟨627841,h,by decide⟩
      · exact ⟨313921,h,by decide⟩
    have more : insert p (insert 6977 (insert 175418497 T)) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨mp,Finset.insert_subset_iff.mpr
        ⟨m1,Finset.insert_subset_iff.mpr ⟨m2,subset⟩⟩⟩
    have nine := Finset.card_le_card more
    rw [Finset.card_insert_of_notMem fresh,
      Finset.card_insert_of_notMem (show 6977 ∉ insert 175418497 T by decide),
      Finset.card_insert_of_notMem (show 175418497 ∉ T by decide), cardT] at nine
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2

/- The path and product bounds are adapted from @drdedge's sibling reduction H3.R1.H1.R3. Here the lower endpoint for kernel primes is 4000. -/
namespace Graham73
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C11 Erdos1052C16

/-- Smooth weights over the full Euler product, allowing a discount for
any selected kernel primes congruent to two modulo three. -/
lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (bad : ∀ z ∈ B, z%3 = 2) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - 2/(3*(z:ℚ)-2)) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := by
    have hu : (2622:ℚ) ≤ u := by exact_mod_cast big h
    dsimp [w]; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    norm_num [c,w] at est ⊢; exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2)) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,bad z hz,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

end Graham73

namespace Graham73
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem master_refined {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem large_parent19 {p L : ℕ} (lim : L ≤ 7000) (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ r = 1783 ∨ L ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 38*L-1 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 13 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 13 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 19 * 1783 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 4 := by omega
      obtain rfl : p = 2 * 19 * 1783 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h152 h607
      interval_cases t <;> revert hp <;> norm_num
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

lemma parent19_of_kernel_gap {P N : Finset ℕ} {m K K' L:ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (hK : ∀ c:ℕ,c.Prime → c ∣ K → c ∈ N)
    (E: (2^m+1)*K'*(∏p ∈ P,(p+1)) = 2^(m+1)*K*∏p ∈ P,p)
    (hNb: ∀z ∈ N,2100 ≤ z) (ker:∀z ∈ N,L ≤ z) (below:1899 ≤ L) (lim:L ≤ 7000)
    (raw:∀ q ∈ P,q<1899 → q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (T3:∀ p ∈ P,3 ∣ p+1 → p = 5) (T5:∀ p ∈ P,5 ∣ p+1 → p = 19)
    (T7:∀ p ∈ P,7 ∣ p+1 → p = 223) (T31:∀ p ∈ P,31 ∣ p+1 → p = 991)
    (T223:∀ p ∈ P,223 ∣ p+1 → p = 1783) (T991:∀ p ∈ P,991 ∣ p+1 → p = 7927) :
    ∀p ∈ P,19 ∣ p+1 → 38*L-1 ≤ p := by
  obtain ⟨closed,_,_,_,_,sq,_,_⟩ := facts hP hK E
  let core : Finset ℕ := {3,5,7,19,31,223,991,1783}
  have parents {p r : ℕ} (hp:p ∈ P) (hc:r ∈ core) (div:r ∣ p+1)
      (nc:p ∉ core) (away:p ≠ 7927) : r = 19 ∨ r = 1783 := by
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (nc (by rw [T3 p hp div]; decide)).elim
    · exact (nc (by rw [T5 p hp div]; decide)).elim
    · exact (nc (by rw [T7 p hp div]; decide)).elim
    · exact Or.inl rfl
    · exact (nc (by rw [T31 p hp div]; decide)).elim
    · exact (nc (by rw [T223 p hp div]; decide)).elim
    · exact (away (T991 p hp div)).elim
    · exact Or.inr rfl
  have bound {p} (hp:p ∈ P) (d:19 ∣ p+1) (big:1899 ≤ p) := large_parent19 lim (hP p hp).1 d
    (sq 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp) (h152:=by omega) (h607:=by omega)
  have gap (q : ℕ) : q ∈ P → q<L → q ∈ core := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hp small
      by_contra nc
      have big : 1899 ≤ q := by by_contra! lt; exact nc (raw q hp lt)
      have only (r : ℕ) (rp:r.Prime) (rn:r ≠ 2) (d:r ∣ q+1) : r = 19 ∨ r = 1783 := by
        have twice := two_mul_le rp rn (hP q hp).1 (hP q hp).2 d
        have rN : r ∉ N := fun h => by have := ker r h; omega
        exact parents hp (ih r (by omega) (closed r rp rn rN q hp d) (by omega)) d nc (by omega)
      by_cases d19 : 19 ∣ q+1
      · have t := bound hp d19 big (fun r rp rn d => (only r rp rn d).elim Or.inl (fun h => Or.inr (Or.inl h)))
        omega
      by_cases d1783 : 1783 ∣ q+1
      · obtain ⟨j,hj⟩ := d1783
        have x : q = 3565 ∨ q = 5348 := by omega
        have prime := (hP q hp).1
        rcases x with rfl|rfl <;> norm_num at prime
      have noOdd (r : ℕ) (rp : r.Prime) (rn : r ≠ 2) (d : r ∣ q+1) : False := by
        rcases only r rp rn d with rfl|rfl
        · exact d19 d
        · exact d1783 d
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with ⟨k,hk⟩ | ⟨r,rp,dr,odd⟩
      swap
      · exact noOdd r rp (by rintro rfl; exact absurd odd (by decide)) dr
      have := mersenne_small7 (hP q hp).1 hk (by omega)
      omega
  intro p hp d
  have nc : p ∉ core := by
    intro hc
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at d
  have big :1899 ≤ p := by by_contra! small; exact nc (raw p hp small)
  apply bound hp d big
  intro r rp rn dr
  by_cases ge : L ≤ r
  · exact Or.inr (Or.inr ge)
  have rN : r ∉ N := fun h => ge (ker r h)
  have away : p ≠ 7927 := by rintro rfl; norm_num at d
  exact (parents hp (gap r (closed r rp rn rN p hp dr) (by omega)) dr nc away).elim Or.inl (fun h => Or.inr (Or.inl h))

lemma relaxed7927 {p : ℕ} (hp:p.Prime) (hd:7927 ∣ p+1) (sq:¬7927*7927 ∣ p+1)
    (other:∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 1014655 ≤ p := by
  by_contra! small
  apply (not_le.mpr small)
  apply T7927w hp hd sq
  intro r hr r2 dr
  by_contra! lt
  have co := (Nat.coprime_primes hr (by norm_num : Nat.Prime 7927)).mpr (show r ≠ 7927 by omega)
  have both := Nat.le_of_dvd (by positivity : 0<p+1) (co.mul_dvd_of_dvd_of_dvd dr hd)
  have := other r hr r2 dr
  omega

theorem obstruct_out {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then 239 else 424)/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

theorem obstruct_in {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (L : ℕ) (opts : L = 4000 ∨ L = 7000) (ker : ∀ r ∈ N, L ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then (if L = 7000 then 176 else 171) else (if L = 7000 then 361 else 349))/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ L := by omega
  have lim : L ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*L-1) (by omega) hge (hB p hp).2 (by rcases opts with rfl|rfl <;> norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; rcases opts with rfl|rfl <;> norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    rcases opts with rfl|rfl <;> by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Graham73

namespace Graham73
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

/- Every admissible support forces a lower bound on its discounted smooth sum. -/
set_option maxHeartbeats 1000000 in
theorem necessary {n : ℕ} {S B : Finset ℕ} {L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 2 ≤ S.card) (opts : L = 4000 ∨ L = 7000) (ker : ∀r ∈ S,L ≤ r)
    (incl : B ⊆ S) (bad : ∀r ∈ B,r%3 = 2) :
    let c : ℚ := 4/3*(7866/7862)
    let rate := c*((∏z ∈ S,(z:ℚ)/(z-1))-1)-(∑z ∈ B,(c/z-2/(3*(z:ℚ)-2)))
    (if 7927 ∣ n ∧ ¬7927^2 ∣ n then
        (if 8191 ∣ n ∧ ¬8191^2 ∣ n then (if L = 7000 then 176 else 171) else (if L = 7000 then 361 else 349))
      else if 8191 ∣ n ∧ ¬8191^2 ∣ n then 239 else 424)/1000000 < rate := by
  intro c rate
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  simp only [←inP 7927 (by norm_num) (by decide),←inP 8191 (by norm_num) (by decide)]
  by_contra! cap
  have lt : rate<1 := by split_ifs at cap <;> linarith
  have hD := discounted_sum (fun z hz => ⟨(hNS z hz).1,show 2622 ≤ z by have b := ker z hz; clear * - opts b; omega⟩) incl bad
  by_cases m : 7927 ∈ P
  · rw [if_pos m] at cap
    exact obstruct_in hP hNS hK hKr hKK1 hNb L opts ker raw rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 m ((hmem _).mp m).2.2.2 n607
  · rw [if_neg m] at cap
    exact obstruct_out hP hNS hK hKr hKK1 hNb rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 n607 m


end Graham73

namespace No73Arithmetic

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 (fermat_order_dvd)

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



set_option maxRecDepth 12000 in
theorem large_seed_prime : Nat.Prime 1137948235396559809 := by
  apply prime_of_cert 1137948235396559809 19 [2,2,2,2,2,2,3,13,73,349,206203,86783] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num

-- The Cunningham table, base 2+, exponent 1168, gives W as a divisor.
-- Divisibility and the small-factor sieve are checked below. Primality of W is unnecessary.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem fourth_seed :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^1168+1 ∧ q%3=2 ∧ 262144 ≤ q := by
  let W : ℕ := 789688536844684328364305871688941510968356033000351798926398711362886984174316007313175568806316100993
  have hW : W ∣ 2^1168+1 := by decide
  obtain ⟨q,hp,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 W (by decide)
  have seed := hd.trans hW
  refine ⟨q,hp,seed,hm,?_⟩
  by_contra! small
  have qt : 2 < q := by
    have := hp.two_le
    by_contra! le
    obtain rfl : q=2 := by omega
    exact (show ¬2 ∣ W by decide) hd
  have d := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.direct_order_dvd hp qt
    (by decide : 2^4 ∣ 1168) seed
  change 32 ∣ q-1 at d
  have repr : q = 96 * (q/96) + 65 := by omega
  have sieve : (List.range 2731).all (fun j => W % (96*j+65) != 0) = true := by decide
  have hit := List.all_eq_true.mp sieve (q/96) (List.mem_range.mpr (by omega))
  rw [← repr] at hit
  simpa [Nat.mod_eq_zero_of_dvd hd] using hit

end No73Arithmetic

namespace No73Arithmetic
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2 (gap)

theorem rate_bound {S : Finset ℕ} {q : ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (admissible : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101/2097)
    (m4 : 4673 ∈ S) (mF : 65537 ∈ S) (mP : 1137948235396559809 ∈ S) (mq : q ∈ S)
    (qbig : 262144 ≤ q) (qmod : q%3 = 2) (cap : S.card ≤ 5) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ ({4673,65537} : Finset ℕ), (c/z-2/(3*(z:ℚ)-2))) ≤ 171/1000000 := by
  intro c
  let T : Finset ℕ := {4673,65537,1137948235396559809,q}
  have e4 : (4673:ℕ) ≠ q := by omega
  have eF : (65537:ℕ) ≠ q := by omega
  have eP : (1137948235396559809:ℕ) ≠ q := by rintro rfl; norm_num at qmod
  have incl : T ⊆ S := by
    simp only [T,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨m4,mF,mP,mq⟩
  have num : T.card = 4 := by norm_num [T,e4,eF,eP]
  have nr : (S \ T).card ≤ 1 := by rw [Finset.card_sdiff_of_subset incl,num]; omega
  have extra (t : ℕ) (ht : t ∈ S \ T) : 113000 ≤ t := by
    obtain ⟨tin,tout⟩ := Finset.mem_sdiff.mp ht
    have tc := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨tin,incl⟩)
    rw [Finset.card_insert_of_notMem tout,num] at tc
    have eq : S.card = 5 := by omega
    have ne4 : t ≠ 4673 := by rintro rfl; exact tout (by simp [T])
    have neF : t ≠ 65537 := by rintro rfl; exact tout (by simp [T])
    have sub : ({t,4673,65537}: Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,tin,m4,mF]
    let g (z : ℕ) : ℚ := ((z:ℚ)+1)/((z:ℚ)-2-S.card)
    have one (z : ℕ) (hz : z ∈ S) : 1 ≤ g z := by
      have sz : (S.card:ℚ) + 3 ≤ z := by exact_mod_cast size z hz
      apply (one_le_div (show 0 < (z:ℚ)-2-S.card by linarith)).mpr
      linarith
    have p := Finset.prod_le_prod_of_subset_of_one_le (f := g) sub
      (fun z h => zero_le_one.trans (one z (sub h))) (fun z h _ => one z h)
    have h := p.trans admissible
    simp only [Finset.prod_insert (show t ∉ ({4673,65537}:Finset ℕ) by simp [ne4,neF]),
      Finset.prod_insert (show (4673:ℕ) ∉ ({65537}:Finset ℕ) by decide),
      Finset.prod_singleton] at h
    dsimp only [g] at h
    rw [eq] at h
    norm_num at h
    have sz := size t tin
    rw [eq] at sz
    have tq : (8:ℚ) ≤ t := by exact_mod_cast sz
    field_simp [show 0 < (t:ℚ)-2-5 by linarith,show 0 < (t:ℚ)-7 by linarith] at h
    by_contra! ht
    have tq' : (t:ℚ) < 113000 := by exact_mod_cast ht
    linarith
  let f (z : ℕ) : ℚ := (z:ℚ)/(z-1)
  have mono (z b : ℕ) (hb : 1 < b) (hbz : b ≤ z) : f z ≤ (b:ℚ)/(b-1) := by
    have bq : (1:ℚ) < b := by exact_mod_cast hb
    have zq : (b:ℚ) ≤ z := by exact_mod_cast hbz
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have nonneg (z : ℕ) (hz : z ∈ S) : 0 ≤ f z := by
    have sz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast size z hz
    apply div_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α:=ℚ) S.card])
  have tail : ∏ z ∈ S \ T, f z ≤ (113000/112999 : ℚ) := by
    calc
      _ ≤ ∏ _z ∈ S \ T, (113000/112999 : ℚ) := by
        apply Finset.prod_le_prod (fun z h => nonneg z (Finset.mem_sdiff.mp h).1)
        intro z h
        have step := mono z 113000 (by decide) (extra z h)
        norm_num at step ⊢
        exact step
      _ = (113000/112999 : ℚ)^(S \ T).card := by simp only [Finset.prod_const]
      _ ≤ (113000/112999 : ℚ)^1 := pow_le_pow_right₀ (by norm_num) nr
      _ = _ := pow_one _
  have fq : f q ≤ (262144/262143 : ℚ) := by
    have step := mono q 262144 (by decide) qbig
    norm_num at step ⊢
    exact step
  have known : ∏ z ∈ T, f z ≤ (4673/4672 : ℚ)*(65537/65536*
      (1137948235396559809/1137948235396559808*(262144/262143))) := by
    calc
      _ = f 4673*(f 65537*(f 1137948235396559809*f q)) := by norm_num [T,e4,eF,eP,Finset.prod_insert]
      _ ≤ f 4673*(f 65537*(f 1137948235396559809*(262144/262143))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left fq (nonneg _ mP)) (nonneg _ mF)) (nonneg _ m4)
      _ = _ := by norm_num [f]
  have total := mul_le_mul tail known (Finset.prod_nonneg (fun z h => nonneg z (incl h))) (by norm_num)
  rw [Finset.prod_sdiff incl] at total
  change c*((∏ z ∈ S,f z)-1)-_ ≤ _
  norm_num [c,Finset.prod_insert] at total ⊢
  linarith only [total]

end No73Arithmetic

namespace No73Arithmetic
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2 (gap lift_factor)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem exclude_73 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (prod : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n) : ¬ 73 ∣ padicValNat 2 n := by
  intro d73
  have size (z : ℕ) (hz : z ∈ S) := (adm z hz).2
  have mF := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) ha)
  have ns : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩
  have min := adm_ge_2100 ns prod
  obtain ⟨K,K',P,hP,hK,_,_,balance,hmem⟩ := setup7 hn hS h2
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK balance
  have oddBlock : 2^1168+1 ∣ 2^padicValNat 2 n+1 :=
    lift_factor phase (by decide : Nat.Coprime 73 16) d73 (dvd_refl _)
  have m4 : 4673 ∈ S := by
    by_contra outside
    have sp := seed 4673 (by norm_num) (by decide) outside ((by decide : 4673 ∣ 2^1168+1).trans oddBlock)
    have s41 := parent 41 (by norm_num) (by decide) (big_notMem min (by decide)) 4673 sp (by decide)
    have bad := small 41 (by norm_num) ((hmem 41).mp s41).2.2.1 (by decide)
    norm_num at bad
  have simple (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ n) (hlt : p < 2100) : p ∈ P :=
    (hmem p).mpr ⟨hp,p2,hd,big_notMem min hlt⟩
  have mP : 1137948235396559809 ∈ S := by
    by_contra outside
    have sp := seed _ large_seed_prime (by decide) outside
      ((by decide : 1137948235396559809 ∣ 2^1168+1).trans oddBlock)
    have bad := unique 5 (by norm_num) (by decide) (big_notMem min (by decide))
      _ sp 19 (simple 19 (by norm_num) (by decide) h19 (by decide)) (by decide) (by decide)
    norm_num at bad
  obtain ⟨q,hq,root,qmod,qbig⟩ := fourth_seed
  have mq : q ∈ S := by
    by_contra outside
    have sp := seed q hq (by clear * - qbig; omega) outside (root.trans oddBlock)
    have bad := unique 3 (by norm_num) (by decide) (big_notMem min (by decide))
      q sp 5 (simple 5 (by norm_num) (by decide) h5 (by decide))
      (show 3 ∣ q+1 by clear * - qmod; omega) (by decide)
    exact (show q ≠ 5 by clear * - qbig; omega) bad
  have lower (z : ℕ) (hz : z ∈ S) : 4000 ≤ z := by
    by_contra! lt
    exact gap size prod hz m4 mF (by clear * - lt; omega) (by clear * - lt; omega) (by decide)
  have cap : S.card ≤ 5 := by
    have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.kernel_lower_bound adm prod 4673 m4
    clear * - floor
    omega
  have two : 2 ≤ S.card := by
    have inc : ({4673,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,m4,mF]
    simpa using Finset.card_le_card inc
  have Binc : ({4673,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,m4,mF]
  have twoMod (p : ℕ) (hp : p ∈ ({4673,65537}:Finset ℕ)) : p%3=2 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have required := Graham73.necessary (L := 4000) hn hS adm prod h3 h5 h7 h19 h31 small
    h223 h991 h1783 ha two (Or.inl rfl) lower Binc twoMod
  have allowed := rate_bound size prod m4 mF mP mq qbig qmod cap
  dsimp only at required allowed
  norm_num only [show ¬(4000:ℕ)=7000 by decide,if_false] at required
  split_ifs at required <;> linarith only [required,allowed]

end No73Arithmetic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ r hr
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS adm prod h4 h3 h5 h7 h19 universal h16 h64 h31 small
    h223 h991 h1783 h48 thick card hrS hrSeed hrResidue h16384 floor ha fermat
  have size (z : ℕ) (hz : z ∈ S) := (adm z hz).2
  have hF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, fermat⟩
  have separation (u : ℕ) (hu : u ∈ S) (ule : u ≤ 5953)
      (v : ℕ) (hv : v ∈ S) (vle : v ≤ 7447) : u = v := by
    by_contra h
    exact gap size prod hu hv hF h ule vle
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) h48)
  have admissible : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩
  have kernelMin := adm_ge_2100 admissible prod
  obtain ⟨K, K', P, hP, hK, _, _, balance, hmem⟩ := setup7 hn hS h2
  obtain ⟨parent, seed, _, _, _, _, _, _⟩ := facts hP hK balance
  have force (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hpd : p ∣ 2 ^ padicValNat 2 n + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hqsmall : q < 1899)
      (excluded : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) (hqp : q ∣ p + 1) : p ∈ S := by
    by_contra outside
    have simple := seed p hp hp2 outside hpd
    have qSimple := parent q hq hq2 (big_notMem kernelMin (lt_trans hqsmall (by decide))) p simple hqp
    have listed := small q hq ((hmem q).mp qSimple).2.2.1 hqsmall
    apply excluded
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using listed
  obtain ⟨h17,h31a,h73,h109⟩ := forced ha force
  have no73 := No73Arithmetic.exclude_73 hn hS adm prod h3 h5 h7 h19 h31 small
    h223 h991 h1783 h48 ha fermat
  let D := ({17,31,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)
  have inc : D ⊆ ({17,31,73,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n) := by
    intro j hj
    obtain ⟨inside,divides⟩ := Finset.mem_filter.mp hj
    have sub : ({17,31,109}:Finset ℕ) ⊆ {17,31,73,109} := by decide
    exact Finset.mem_filter.mpr ⟨sub inside,divides⟩
  have atMost : D.card ≤ 1 := (Finset.card_le_card inc).trans (exclusive size prod hF h17 h31a h73 h109)
  by_cases empty : D.card = 0
  · exact (hA n hn hsq S hS adm prod h4 h3 h5 h7 h19 universal h16 h64 h31 small
      h223 h991 h1783 h48 thick card floor ha fermat separation no73 empty).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right A B)
    have countOne : D.card = 1 := Nat.le_antisymm atMost (Nat.pos_of_ne_zero empty)
    have c17 (hd : 17 ∣ padicValNat 2 n) : 5441 ∈ S ∧ S.card ≤ 6 := by
      have h := h17 hd
      have hlt := card_test (k := 7) size prod h hF (by decide) (by norm_num)
      exact ⟨h, Nat.le_of_lt_succ hlt⟩
    have c31 (hd : 31 ∣ padicValNat 2 n) : 5953 ∈ S ∧ 251969 ∈ S ∧ S.card ≤ 7 := by
      have h := h31a hd
      have hlt := card_test (k := 8) size prod h hF (by decide) (by norm_num)
      exact ⟨h, second_of_31 ha force hd, Nat.le_of_lt_succ hlt⟩
    have c73 (hd : 73 ∣ padicValNat 2 n) : 4673 ∈ S ∧ S.card ≤ 5 := by
      have h := h73 hd
      have hlt := card_test (k := 6) size prod h hF (by decide) (by norm_num)
      exact ⟨h, Nat.le_of_lt_succ hlt⟩
    have c109 (hd : 109 ∣ padicValNat 2 n) :
        6977 ∈ S ∧ 175418497 ∈ S ∧ (627841 ∈ S ∨ 313921 ∈ S) ∧ S.card ≤ 9 := by
      have h := h109 hd
      have hlt := card_test (k := 10) size prod h hF (by decide) (by norm_num)
      obtain ⟨p175,p627,p313,seed175,seed627⟩ := factors109 ha hd
      have m175 := force 175418497 1291 p175 (by decide) seed175 (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
      refine ⟨h,m175,?_,Nat.le_of_lt_succ hlt⟩
      by_cases m627 : 627841 ∈ S
      · exact Or.inl m627
      · right
        by_contra m313
        have s627 := seed 627841 p627 (by decide) m627 seed627
        have s313 := parent 313921 p313 (by decide) m313 627841 s627 (by decide)
        have s17 := parent 17 (by norm_num) (by decide) (big_notMem kernelMin (by decide))
          313921 s313 (by decide)
        have bad := small 17 (by norm_num) ((hmem 17).mp s17).2.2.1 (by decide)
        norm_num at bad
    have someDiv : 17 ∣ padicValNat 2 n ∨ 31 ∣ padicValNat 2 n ∨
        73 ∣ padicValNat 2 n ∨ 109 ∣ padicValNat 2 n := by
      obtain ⟨d,hd⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
      dsimp only [D] at hd
      obtain ⟨inside,divides⟩ := Finset.mem_filter.mp hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at inside
      rcases inside with rfl | rfl | rfl
      · exact Or.inl divides
      · exact Or.inr (Or.inl divides)
      · exact Or.inr (Or.inr (Or.inr divides))
    have cross := fermat_six c17 c31 c73
      (fun hd => ⟨(c109 hd).1,(c109 hd).2.1,(c109 hd).2.2.1⟩) size prod someDiv
    exact hB n hn hsq S hS adm prod h4 h3 h5 h7 h19 universal h16 h64 h31 small
      h223 h991 h1783 h48 thick card floor ha fermat separation no73 countOne
      c17 c31 c109 cross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2
