import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3.H2.R1.H1
-- Credit: @jannces
-- main settles every odd prime p < 61 dividing a = v2(n) except 23 and 37, by explicit
-- prime chains through 2^(4p)+1 (each prime q exactly dividing n forces q+1 | 2n).
-- H1, H2: the remaining small primes 23, 37 (need large primality certificates).
-- H3: the residual case where every odd prime factor of a is at least 61.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    padicValNat 2 n % 8 = 4 → 23 ∣ padicValNat 2 n → False

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    padicValNat 2 n % 8 = 4 → 37 ∣ padicValNat 2 n → False

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) → n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 8 = 4 →
    (∀ m k : ℕ, Odd m → m ∣ padicValNat 2 n → Odd k → k ∣ n.factorization 17 →
      m.divisors.card + k.divisors.card ≤ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p = 2 ∨ 61 ≤ p) → padicValNat 2 n ≤ A

lemma umem {n d : ℕ} : d ∈ n.divisors.filter (fun d => d.Coprime (n / d)) ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [Finset.mem_filter, Nat.mem_divisors, and_assoc]

lemma usum_mul {u v : ℕ} (huv : u.Coprime v) (hu : u ≠ 0) (hv : v ≠ 0) :
    (∑ d ∈ (u*v).divisors.filter (fun d => d.Coprime (u*v / d)), d) =
    (∑ d ∈ u.divisors.filter (fun d => d.Coprime (u / d)), d) *
    (∑ d ∈ v.divisors.filter (fun d => d.Coprime (v / d)), d) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun x => x.1 * x.2) (fun d => (d.gcd u, d.gcd v))
  · rintro ⟨d1, d2⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, umem] at h ⊢
    obtain ⟨⟨h1, -, c1⟩, ⟨h2, -, c2⟩⟩ := h
    refine ⟨mul_dvd_mul h1 h2, mul_ne_zero hu hv, ?_⟩
    rw [← Nat.div_mul_div_comm h1 h2]
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_right c1
      exact Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) huv)
    · apply Nat.Coprime.mul_right _ c2
      exact Nat.Coprime.coprime_dvd_left h2 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) huv.symm)
  · intro d h
    simp only [Finset.mem_coe, Finset.mem_product, umem] at h ⊢
    obtain ⟨hd, -, c⟩ := h
    have key : d.gcd u * d.gcd v = d := by
      rw [← Nat.Coprime.gcd_mul d huv]; exact Nat.gcd_eq_left hd
    have hq : u * v / d = (u / d.gcd u) * (v / d.gcd v) := by
      rw [Nat.div_mul_div_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _), key]
    rw [hq] at c
    refine ⟨⟨Nat.gcd_dvd_right _ _, hu, ?_⟩, ⟨Nat.gcd_dvd_right _ _, hv, ?_⟩⟩
    · exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) c)
    · exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) c)
  · rintro ⟨d1, d2⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, umem] at h
    obtain ⟨⟨h1, -, c1⟩, ⟨h2, -, c2⟩⟩ := h
    have e1 : (d1 * d2).gcd u = d1 := by
      rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel d1 (Nat.Coprime.coprime_dvd_left h2 huv.symm)]
      exact Nat.gcd_eq_left h1
    have e2 : (d1 * d2).gcd v = d2 := by
      rw [Nat.Coprime.gcd_mul_left_cancel d2 (Nat.Coprime.coprime_dvd_left h1 huv)]
      exact Nat.gcd_eq_left h2
    simp [e1, e2]
  · intro d h
    simp only [Finset.mem_coe, umem] at h
    rw [← Nat.Coprime.gcd_mul d huv]; exact Nat.gcd_eq_left h.1
  · intro x _; rfl

lemma usum_pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p^k).divisors.filter (fun d => d.Coprime (p^k / d)), d) = p^k + 1 := by
  have : (p^k).divisors.filter (fun d => d.Coprime (p^k / d)) = {1, p^k} := by
    ext d
    simp only [umem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, -, c⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
      rw [Nat.pow_div hj hp.pos] at c
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · left; simp [h0]
      rcases Nat.eq_zero_or_pos (k - j) with h1 | h1
      · right; congr 1; omega
      exfalso
      have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p h0.ne') (Nat.Coprime.coprime_dvd_right (dvd_pow_self p h1.ne') c)
      simp [Nat.coprime_self] at this
      exact hp.one_lt.ne' this
    · rintro (rfl | rfl)
      · exact ⟨one_dvd _, pow_ne_zero _ hp.ne_zero, Nat.coprime_one_left _⟩
      · exact ⟨dvd_refl _, pow_ne_zero _ hp.ne_zero, by rw [Nat.div_self (pow_pos hp.pos _)]; exact Nat.coprime_one_right _⟩
  rw [this, Finset.sum_pair]
  · ring
  · exact (Nat.one_lt_pow hk hp.one_lt).ne

lemma up_usum {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d) = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have : n.divisors.filter (fun d => d.Coprime (n / d)) = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    rw [umem]
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hd, hn0, c⟩
      by_cases hdn : d = n
      · left; exact hdn
      · right
        have := Nat.le_of_dvd hn hd
        have : 0 < d := Nat.pos_of_dvd_of_pos hd hn
        exact ⟨⟨by omega, by omega⟩, hd, c⟩
    · rintro (rfl | ⟨-, hd, c⟩)
      · exact ⟨dvd_refl _, hn.ne', by simp [Nat.div_self hn]⟩
      · exact ⟨hd, hn.ne', c⟩
  rw [this, Finset.sum_insert, hs]
  · ring
  · simp [Erdos1052.properUnitaryDivisors]

lemma usum_dvd {n u : ℕ} (hn : n ≠ 0) (hu : u ∣ n) (hc : u.Coprime (n / u)) :
    (∑ d ∈ u.divisors.filter (fun d => d.Coprime (u / d)), d) ∣
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d) := by
  obtain ⟨v, rfl⟩ := hu
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hn
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hu0)] at hc
  rw [usum_mul hc hu0 hv0]
  exact dvd_mul_right _ _

lemma pp_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hk : n.factorization p ≠ 0) :
    p ^ (n.factorization p) + 1 ∣ 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h := usum_dvd hn0 (Nat.ordProj_dvd n p) (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn0))
  rw [usum_pp hp hk, up_usum hn] at h
  exact h

lemma odd_dvd {n q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ 2 * n) : q ∣ n := by
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h) h2
  · exact h

lemma sqkill {n r : ℕ} (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hr : r.Prime) (h2 : r ≠ 2) (h17 : r ≠ 17) (hd : r ^ 2 ∣ 2 * n) : False := by
  have hc : Nat.Coprime (r ^ 2) 2 := Nat.Coprime.pow_left _ ((Nat.coprime_primes hr Nat.prime_two).2 h2)
  exact h17 ((hiff r).1 ⟨hr, h2, hc.dvd_of_dvd_mul_left hd⟩)

lemma fact_one {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hq : q.Prime) (h2 : q ≠ 2) (h17 : q ≠ 17) (hd : q ∣ 2 * n) : n.factorization q = 1 := by
  have hqn := odd_dvd hq h2 hd
  have h1 := (Nat.Prime.dvd_iff_one_le_factorization hq hn.2.ne').1 hqn
  by_contra hne
  have : q ^ 2 ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization hq hn.2.ne').2 (by omega)
  exact h17 ((hiff q).1 ⟨hq, h2, this⟩)

lemma step {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hq : q.Prime) (h2 : q ≠ 2) (h17 : q ≠ 17) (hd : q ∣ 2 * n) : q + 1 ∣ 2 * n := by
  have h := pp_dvd hn hq (by rw [fact_one hn hiff hq h2 h17 hd]; norm_num)
  rwa [fact_one hn hiff hq h2 h17 hd, pow_one] at h

lemma pairstep {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17) (hpd : p ∣ 2 * n)
    (hq : q.Prime) (h2 : q ≠ 2) (h17 : q ≠ 17) (hd : q ∣ 2 * n) (hpq : p ≠ q) :
    (p + 1) * (q + 1) ∣ 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpn := odd_dvd hp hp2 hpd
  have hqn := odd_dvd hq h2 hd
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hu : p * q ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd cpq hpn hqn
  have fp := fact_one hn hiff hp hp2 hp17 hpd
  have fq := fact_one hn hiff hq h2 h17 hd
  have hc : (p * q).Coprime (n / (p * q)) := by
    obtain ⟨w, hw⟩ := hu
    have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    rw [hw, Nat.mul_div_cancel_left _ hpq0]
    apply Nat.Coprime.mul_left
    · apply (Nat.Prime.coprime_iff_not_dvd hp).2
      intro hpw
      have : p ^ 2 ∣ n := by
        rw [hw]; obtain ⟨t, rfl⟩ := hpw; exact ⟨q * t, by ring⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).1 this
      omega
    · apply (Nat.Prime.coprime_iff_not_dvd hq).2
      intro hqw
      have : q ^ 2 ∣ n := by
        rw [hw]; obtain ⟨t, rfl⟩ := hqw; exact ⟨p * t, by ring⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization hq hn0).1 this
      omega
  have h := usum_dvd hn0 hu hc
  rw [usum_mul cpq hp.ne_zero hq.ne_zero, up_usum hn] at h
  have e1 := usum_pp hp one_ne_zero
  have e2 := usum_pp hq one_ne_zero
  simp only [pow_one] at e1 e2
  rwa [e1, e2] at h

lemma A_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 8 = 4) :
    2 ^ (padicValNat 2 n) + 1 ∣ 2 * n := by
  have e : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [e] at ha ⊢
  exact pp_dvd hn Nat.prime_two (by omega)

lemma A_sub {a p : ℕ} (ha : a % 8 = 4) (hp : Odd p) (hpa : p ∣ a) : 2 ^ (4 * p) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨t, rfl⟩ := hpa
  have h4 : 4 ∣ t := by
    have : 4 ∣ p * t := by omega
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hp)) this
  obtain ⟨s, rfl⟩ := h4
  have e : p * (4 * s) = 4 * (p * s) := by ring
  rw [e] at ha
  have hs : Odd (p * s) := by rw [Nat.odd_iff]; omega
  have hs' : Odd s := (Nat.odd_mul.1 hs).2
  have : 2 ^ (p * (4 * s)) + 1 = (2 ^ (4 * p)) ^ s + 1 ^ s := by
    rw [one_pow, ← pow_mul]; ring_nf
  rw [this]
  exact Odd.nat_add_dvd_pow_add_pow _ _ hs'

set_option maxRecDepth 100000 in
lemma kill3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 3 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d241 : 241 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s241 := step hn hiff (q := 241) (by norm_num) (by norm_num) (by norm_num) d241
  exact sqkill hiff (r := 11) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s241)

set_option maxRecDepth 100000 in
lemma kill5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 5 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d61681 : 61681 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s61681 := step hn hiff (q := 61681) (by norm_num) (by norm_num) (by norm_num) d61681
  have d30841 : 30841 ∣ 2 * n := dvd_trans (by norm_num) s61681
  have s30841 := step hn hiff (q := 30841) (by norm_num) (by norm_num) (by norm_num) d30841
  have d2203 : 2203 ∣ 2 * n := dvd_trans (by norm_num) s30841
  have s2203 := step hn hiff (q := 2203) (by norm_num) (by norm_num) (by norm_num) d2203
  have d19 : 19 ∣ 2 * n := dvd_trans (by norm_num) s2203
  have d29 : 29 ∣ 2 * n := dvd_trans (by norm_num) s2203
  have pp := pairstep hn hiff (p := 19) (q := 29) (by norm_num) (by norm_num) (by norm_num) d19 (by norm_num) (by norm_num) (by norm_num) d29 (by norm_num)
  exact sqkill hiff (r := 5) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) pp)

set_option maxRecDepth 100000 in
lemma kill7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 7 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d15790321 : 15790321 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s15790321 := step hn hiff (q := 15790321) (by norm_num) (by norm_num) (by norm_num) d15790321
  have d1361 : 1361 ∣ 2 * n := dvd_trans (by norm_num) s15790321
  have d5801 : 5801 ∣ 2 * n := dvd_trans (by norm_num) s15790321
  have pp := pairstep hn hiff (p := 1361) (q := 5801) (by norm_num) (by norm_num) (by norm_num) d1361 (by norm_num) (by norm_num) (by norm_num) d5801 (by norm_num)
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) pp)

set_option maxRecDepth 100000 in
lemma kill11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 11 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d353 : 353 ∣ 2 * n := dvd_trans (by norm_num) hA
  have d2931542417 : 2931542417 ∣ 2 * n := dvd_trans (by norm_num) hA
  have pp := pairstep hn hiff (p := 353) (q := 2931542417) (by norm_num) (by norm_num) (by norm_num) d353 (by norm_num) (by norm_num) (by norm_num) d2931542417 (by norm_num)
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) pp)

set_option maxRecDepth 100000 in
lemma kill13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 13 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d858001 : 858001 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s858001 := step hn hiff (q := 858001) (by norm_num) (by norm_num) (by norm_num) d858001
  have d337 : 337 ∣ 2 * n := dvd_trans (by norm_num) s858001
  have s337 := step hn hiff (q := 337) (by norm_num) (by norm_num) (by norm_num) d337
  exact sqkill hiff (r := 13) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s337)

set_option maxRecDepth 100000 in
lemma kill17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 17 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d354689 : 354689 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s354689 := step hn hiff (q := 354689) (by norm_num) (by norm_num) (by norm_num) d354689
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s354689)

set_option maxRecDepth 100000 in
lemma kill19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 19 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d1217 : 1217 ∣ 2 * n := dvd_trans (by norm_num) hA
  have d148961 : 148961 ∣ 2 * n := dvd_trans (by norm_num) hA
  have pp := pairstep hn hiff (p := 1217) (q := 148961) (by norm_num) (by norm_num) (by norm_num) d1217 (by norm_num) (by norm_num) (by norm_num) d148961 (by norm_num)
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) pp)

set_option maxRecDepth 100000 in
lemma kill29 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 29 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d59393 : 59393 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s59393 := step hn hiff (q := 59393) (by norm_num) (by norm_num) (by norm_num) d59393
  have d521 : 521 ∣ 2 * n := dvd_trans (by norm_num) s59393
  have s521 := step hn hiff (q := 521) (by norm_num) (by norm_num) (by norm_num) d521
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s521)

set_option maxRecDepth 100000 in
lemma kill31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 31 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d290657 : 290657 ∣ 2 * n := dvd_trans (by norm_num) hA
  have d3770202641 : 3770202641 ∣ 2 * n := dvd_trans (by norm_num) hA
  have pp := pairstep hn hiff (p := 290657) (q := 3770202641) (by norm_num) (by norm_num) (by norm_num) d290657 (by norm_num) (by norm_num) (by norm_num) d3770202641 (by norm_num)
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) pp)

set_option maxRecDepth 100000 in
lemma kill41 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 41 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d13121 : 13121 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s13121 := step hn hiff (q := 13121) (by norm_num) (by norm_num) (by norm_num) d13121
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s13121)

set_option maxRecDepth 100000 in
lemma kill43 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 43 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d3855260977 : 3855260977 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s3855260977 := step hn hiff (q := 3855260977) (by norm_num) (by norm_num) (by norm_num) d3855260977
  have d3727 : 3727 ∣ 2 * n := dvd_trans (by norm_num) s3855260977
  have s3727 := step hn hiff (q := 3727) (by norm_num) (by norm_num) (by norm_num) d3727
  have d233 : 233 ∣ 2 * n := dvd_trans (by norm_num) s3727
  have s233 := step hn hiff (q := 233) (by norm_num) (by norm_num) (by norm_num) d233
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s233)

set_option maxRecDepth 100000 in
lemma kill47 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 47 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d23592342593 : 23592342593 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s23592342593 := step hn hiff (q := 23592342593) (by norm_num) (by norm_num) (by norm_num) d23592342593
  have d525887 : 525887 ∣ 2 * n := dvd_trans (by norm_num) s23592342593
  have s525887 := step hn hiff (q := 525887) (by norm_num) (by norm_num) (by norm_num) d525887
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s525887)

set_option maxRecDepth 100000 in
lemma kill53 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 53 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d1692645313 : 1692645313 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s1692645313 := step hn hiff (q := 1692645313) (by norm_num) (by norm_num) (by norm_num) d1692645313
  have d846322657 : 846322657 ∣ 2 * n := dvd_trans (by norm_num) s1692645313
  have s846322657 := step hn hiff (q := 846322657) (by norm_num) (by norm_num) (by norm_num) d846322657
  have d423161329 : 423161329 ∣ 2 * n := dvd_trans (by norm_num) s846322657
  have s423161329 := step hn hiff (q := 423161329) (by norm_num) (by norm_num) (by norm_num) d423161329
  have d5 : 5 ∣ 2 * n := dvd_trans (by norm_num) s423161329
  have d29 : 29 ∣ 2 * n := dvd_trans (by norm_num) s423161329
  have pp := pairstep hn hiff (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) d5 (by norm_num) (by norm_num) (by norm_num) d29 (by norm_num)
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) pp)

set_option maxRecDepth 100000 in
lemma kill59 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) (hp : 59 ∣ padicValNat 2 n) : False := by
  have hA := dvd_trans (A_sub ha (by decide) hp) (A_dvd hn ha)
  have d1889 : 1889 ∣ 2 * n := dvd_trans (by norm_num) hA
  have s1889 := step hn hiff (q := 1889) (by norm_num) (by norm_num) (by norm_num) d1889
  exact sqkill hiff (r := 3) (by norm_num) (by norm_num) (by norm_num) (dvd_trans (by norm_num) s1889)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, fun n hn hiff h17 ha hdc => hA n hn hiff h17 ha hdc ?_⟩
  intro p hp hpa
  by_contra hcon
  push_neg at hcon
  obtain ⟨hp2, hp61⟩ := hcon
  interval_cases p <;> first
    | (norm_num at hp; done)
    | exact absurd rfl hp2
    | exact kill3 hn hiff ha hpa
    | exact kill5 hn hiff ha hpa
    | exact kill7 hn hiff ha hpa
    | exact kill11 hn hiff ha hpa
    | exact kill13 hn hiff ha hpa
    | exact kill17 hn hiff ha hpa
    | exact kill19 hn hiff ha hpa
    | exact h1 n hn hiff ha hpa
    | exact kill29 hn hiff ha hpa
    | exact kill31 hn hiff ha hpa
    | exact h2 n hn hiff ha hpa
    | exact kill41 hn hiff ha hpa
    | exact kill43 hn hiff ha hpa
    | exact kill47 hn hiff ha hpa
    | exact kill53 hn hiff ha hpa
    | exact kill59 hn hiff ha hpa

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3_H2_R1_H1_R1
