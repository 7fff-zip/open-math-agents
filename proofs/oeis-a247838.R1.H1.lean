import OMAReductions.R_oeis_a247838_R1

/-!
# oeis-a247838.R1.H1: sigma(k) a power of 2 forces k to be a product of distinct Mersenne primes

Classical argument. Induct on `k` through coprime factorisations (`Nat.recOnPrimeCoprime`).

* Coprime step: `sigma(a * b) = sigma(a) * sigma(b)`, so both factors divide a power of 2 and are
  powers of 2; the two sets of Mersenne primes are disjoint since their elements divide the
  coprime numbers `a` and `b`, so their union works for `a * b`.
* Prime power `p ^ n` with `sigma(p ^ n) = 1 + p + ... + p ^ n = 2 ^ e` and `n ≥ 1`:
  - `p = 2`: the sum is odd and at least `3`, impossible.
  - `p` odd: if `n + 1 ≥ 3` the sum exceeds `1` so it is even, hence it has an even number
    `2c` of odd terms and equals `(1 + p) * (1 + p^2 + ... + p^(2(c-1)))`. The second factor is a
    power of 2 larger than `1` (as `c ≥ 2`), hence again has an even number `2d` of terms and is
    divisible by `1 + p ^ 2`. So `1 + p ^ 2` is a power of 2; but it is `2 mod 4` and larger
    than `2`, a contradiction. Hence `n = 1` and `p = 2 ^ e - 1` is a Mersenne prime.
-/

namespace OMAProof.A247838H1

open ArithmeticFunction Finset

lemma geom_mod_two_odd (x b : ℕ) (hx : x % 2 = 1) :
    (∑ k ∈ range b, x ^ k) % 2 = b % 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    have h : x ^ b % 2 = 1 := by rw [Nat.pow_mod, hx]; simp
    omega

lemma geom_two_mod (b : ℕ) (hb : 1 ≤ b) : (∑ k ∈ range b, 2 ^ k) % 2 = 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [sum_range_succ']
  have : 2 ∣ ∑ k ∈ range c, 2 ^ (k + 1) :=
    dvd_sum fun k _ => dvd_pow_self 2 (Nat.succ_ne_zero k)
  rw [pow_zero]
  omega

lemma geom_pair (x c : ℕ) :
    ∑ k ∈ range (2 * c), x ^ k = (1 + x) * ∑ k ∈ range c, (x ^ 2) ^ k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma geom_ge (x b : ℕ) (hb : 2 ≤ b) : 1 + x ≤ ∑ k ∈ range b, x ^ k := by
  have h : ∑ k ∈ range 2, x ^ k ≤ ∑ k ∈ range b, x ^ k :=
    sum_le_sum_of_subset (range_subset_range.2 hb)
  rw [sum_range_succ, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at h
  exact h

lemma pow_two_eq (m i : ℕ) (h : i ∣ 2 ^ m) : ∃ j, i = 2 ^ j := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact ⟨j, hj⟩

lemma two_pow_mod_two {m : ℕ} (hm : m ≠ 0) : 2 ^ m % 2 = 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ]
  omega

lemma odd_geom {x b m : ℕ} (hx : x % 2 = 1) (hx3 : 3 ≤ x) (hb : 3 ≤ b)
    (h : ∑ k ∈ range b, x ^ k = 2 ^ m) : False := by
  have hge := geom_ge x b (by omega)
  have hm : m ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h
    omega
  have hev : b % 2 = 0 := by
    have h1 := geom_mod_two_odd x b hx
    rw [h, two_pow_mod_two hm] at h1
    omega
  obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
  rw [geom_pair] at h
  obtain ⟨j, hj⟩ := pow_two_eq m _ (Dvd.intro_left _ h)
  have hx2 : (x ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hx]
  have hge2 := geom_ge (x ^ 2) c (by omega)
  have hpos : 0 < x ^ 2 := by positivity
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    omega
  have hcev : c % 2 = 0 := by
    have h1 := geom_mod_two_odd (x ^ 2) c hx2
    rw [hj, two_pow_mod_two hj0] at h1
    omega
  obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d := ⟨c / 2, by omega⟩
  rw [geom_pair] at hj
  obtain ⟨i, hi⟩ := pow_two_eq j _ (Dvd.intro _ hj)
  have h4 : (1 + x ^ 2) % 4 = 2 := by
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    have e : 1 + (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 2 := by ring
    rw [e]
    omega
  have h9 : 9 ≤ x ^ 2 := by nlinarith
  rw [hi] at h4
  rcases i with _ | _ | i
  · norm_num at h4
  · norm_num at hi
    omega
  · have e : 2 ^ (i + 1 + 1) = 2 ^ i * 4 := by ring
    rw [e] at h4
    omega

lemma key {p n e : ℕ} (hp : p.Prime) (h : sigma 1 (p ^ n) = 2 ^ e) :
    n = 0 ∨ (n = 1 ∧ p + 1 = 2 ^ e) := by
  rw [sigma_one_apply_prime_pow hp] at h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact Or.inl hn
  right
  rcases hp.eq_two_or_odd with h2 | hodd
  · subst h2
    exfalso
    have h1 := geom_two_mod (n + 1) (by omega)
    rw [h] at h1
    have he : e = 0 := by
      by_contra hne
      rw [two_pow_mod_two hne] at h1
      omega
    subst he
    have h3 := geom_ge 2 (n + 1) (by omega)
    rw [h, pow_zero] at h3
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hn1 : n = 1 := by
      by_contra hne
      exact odd_geom hodd hp3 (show 3 ≤ n + 1 by omega) h
    subst hn1
    refine ⟨rfl, ?_⟩
    rw [← h, sum_range_succ, sum_range_succ, sum_range_zero, pow_zero, pow_one]
    ring

theorem main_aux (k : ℕ) : ∀ e : ℕ, 0 < k → sigma 1 k = 2 ^ e →
    ∃ S : Finset ℕ, (∀ p ∈ S, OMA.S_oeis_a247838.IsMersennePrime p ∧ p ∣ k) ∧
      k = ∏ p ∈ S, p := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => intro e h; omega
  | prime_pow p n hp =>
    intro e _ h
    rcases key hp h with rfl | ⟨rfl, hpe⟩
    · exact ⟨∅, by simp, by simp⟩
    · refine ⟨{p}, ?_, by simp⟩
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact ⟨⟨hp, e, by omega⟩, by simp⟩
  | coprime a b ha hb hab iha ihb =>
    intro e _ h
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at h
    obtain ⟨i, hi⟩ := pow_two_eq e _ (Dvd.intro _ h)
    obtain ⟨j, hj⟩ := pow_two_eq e _ (Dvd.intro_left _ h)
    obtain ⟨Sa, hSa, hA⟩ := iha i (by omega) hi
    obtain ⟨Sb, hSb, hB⟩ := ihb j (by omega) hj
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      exact (hSa p hpa).1.1.ne_one (Nat.eq_one_of_dvd_coprimes hab (hSa p hpa).2 (hSb p hpb).2)
    refine ⟨Sa ∪ Sb, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact ⟨(hSa p hp).1, dvd_mul_of_dvd_left (hSa p hp).2 b⟩
      · exact ⟨(hSb p hp).1, dvd_mul_of_dvd_right (hSb p hp).2 a⟩
    · rw [Finset.prod_union hdisj, ← hA, ← hB]

end OMAProof.A247838H1

theorem OMA.solution : OMA.R_oeis_a247838_R1.H1 := by
  intro k e hk h
  obtain ⟨S, hS, hk'⟩ := OMAProof.A247838H1.main_aux k e hk h
  exact ⟨S, fun p hp => (hS p hp).1, hk'⟩
