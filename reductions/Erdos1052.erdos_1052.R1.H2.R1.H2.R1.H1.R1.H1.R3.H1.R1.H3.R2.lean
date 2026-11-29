import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H3
-- Credit: @jannces
-- main proves (1 + p^(v_p n)) | 2n for unitary perfect n, and kills the 2-adic classes
-- e1 = v_p1(n) with e1 % 4 = 2, e1 % 8 = 4, e1 % 16 = 8 and e2 = v_p2(n) with e2 % 4 = 2,
-- e2 % 8 = 4, e2 % 32 = 16 (via 313-157-79, 17, 97, 25, 17, 97). The residue: 16 | e1 and
-- e2 % 16 = 8 (H1) or 32 | e2 (H2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 512 = 256 →
    2478250459649 ∈ S → 9113387193240421672340993 ∈ S →
    Even (n.factorization 2478250459649) → Even (n.factorization 9113387193240421672340993) →
    n.factorization 2478250459649 % 16 = 0 → n.factorization 9113387193240421672340993 % 16 = 8 →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 512 = 256 →
    2478250459649 ∈ S → 9113387193240421672340993 ∈ S →
    Even (n.factorization 2478250459649) → Even (n.factorization 9113387193240421672340993) →
    n.factorization 2478250459649 % 16 = 0 → n.factorization 9113387193240421672340993 % 32 = 0 →
    padicValNat 2 n ≤ A

lemma cop_iff {m n d1 d2 : ℕ} (hmn : m.Coprime n) (h1 : d1 ∣ m) (h2 : d2 ∣ n) :
    (d1 * d2).Coprime (m * n / (d1 * d2)) ↔ d1.Coprime (m / d1) ∧ d2.Coprime (n / d2) := by
  rw [← Nat.div_mul_div_comm h1 h2]
  have c1 : d1.Coprime (n / d2) :=
    (hmn.coprime_dvd_left h1).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
  have c2 : d2.Coprime (m / d1) :=
    (hmn.symm.coprime_dvd_left h2).coprime_dvd_right (Nat.div_dvd_of_dvd h1)
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  tauto

lemma usum_mul {m n : ℕ} (hmn : m.Coprime n) :
    ∑ d ∈ (m * n).divisors with d.Coprime (m * n / d), d =
      (∑ d ∈ m.divisors with d.Coprime (m / d), d) * ∑ d ∈ n.divisors with d.Coprime (n / d), d := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => x.1 * x.2)
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    refine ⟨⟨Nat.mul_dvd_mul hx.1.1.1 hx.2.1.1, Nat.mul_ne_zero hx.1.1.2 hx.2.1.2⟩, ?_⟩
    exact (cop_iff hmn hx.1.1.1 hx.2.1.1).2 ⟨hx.1.2, hx.2.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_product, Finset.mem_filter] at hx hy
    exact hmn.mul_injOn_divisors (by simp [hx.1.1, hx.2.1]) (by simp [hy.1.1, hy.2.1]) hxy
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.1 hd.1.1
    have hm : m ≠ 0 := fun h => by simp [h] at hd
    have hn : n ≠ 0 := fun h => by simp [h] at hd
    have := (cop_iff hmn h1 h2).1 hd.2
    exact ⟨(d1, d2), by simp [h1, h2, hm, hn]; exact this, rfl⟩
  · intro x hx; rfl

lemma usum_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∑ d ∈ (p ^ e).divisors with d.Coprime (p ^ e / d), d = 1 + p ^ e := by
  have : (p ^ e).divisors.filter (fun d => d.Coprime (p ^ e / d)) = {1, p ^ e} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
      rw [Nat.pow_div hk hp.pos] at hc
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · left; simp
      rcases Nat.eq_zero_or_pos (e - k) with h0 | h0
      · right; congr 1; omega
      · exfalso
        rw [Nat.coprime_pow_left_iff hk0, Nat.coprime_pow_right_iff h0, Nat.coprime_self] at hc
        exact hp.one_lt.ne' hc
    · rintro (rfl | rfl)
      · simp [hp.ne_zero]
      · simp [hp.ne_zero, Nat.div_self (pow_pos hp.pos e)]
  rw [this, Finset.sum_pair]
  exact (Nat.one_lt_pow he.ne' hp.one_lt).ne

lemma usum_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ n.divisors with d.Coprime (n / d), d = 2 * n := by
  obtain ⟨h1, h2⟩ := hn
  unfold Erdos1052.properUnitaryDivisors at h1
  unfold Nat.divisors
  rw [Finset.filter_filter, Finset.sum_filter] at *
  rw [Finset.sum_Ico_succ_top (by omega), h1]
  simp [Nat.div_self h2]
  ring

lemma key {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hpn : p ∣ n) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have e : ∑ d ∈ n.divisors with d.Coprime (n / d), d = (1 + p ^ n.factorization p) *
      ∑ d ∈ (n / p ^ n.factorization p).divisors with
        d.Coprime ((n / p ^ n.factorization p) / d), d := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    rw [usum_mul (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn0)),
      usum_prime_pow hp (hp.factorization_pos_of_dvd hn0 hpn)]
  rw [← usum_eq hn, e]
  exact dvd_mul_right _ _

lemma pow_odd_dvd {x k e : ℕ} (he : e % (2 * k) = k) : x ^ k + 1 ∣ 1 + x ^ e := by
  obtain ⟨m, hm⟩ : ∃ m, e = k * (2 * m + 1) := ⟨e / (2 * k), by
    have := Nat.div_add_mod e (2 * k)
    rw [he] at this
    nlinarith⟩
  rw [hm, pow_mul, add_comm 1]
  simpa using Odd.nat_add_dvd_pow_add_pow (x ^ k) 1 (odd_two_mul_add_one m)

lemma factor_le (S : Finset ℕ) (hS : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (z : ℕ) (hz : z ∈ S) : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
  set f : ℕ → ℚ := fun y => ((y : ℚ) + 1) / ((y : ℚ) - 2 - (S.card : ℚ)) with hf
  have hpos : ∀ y ∈ S, 1 ≤ f y := by
    intro y hy
    have h := (hS y hy).2
    have h' : ((S.card : ℚ) + 3) ≤ (y : ℚ) := by exact_mod_cast h
    simp only [hf]
    rw [one_le_div (by linarith)]
    have : (0:ℚ) ≤ S.card := by positivity
    linarith
  classical
  change ∏ z ∈ S, f z ≤ 2101 / 2097 at hprod
  change f z ≤ 2101 / 2097
  rw [← Finset.mul_prod_erase S f hz] at hprod
  have h1 : (1 : ℚ) ≤ ∏ x ∈ S.erase z, f x := by
    have := Finset.prod_le_prod (ι := ℕ) (R := ℚ) (s := S.erase z) (f := fun _ => (1:ℚ))
      (g := f) (fun _ _ => zero_le_one) (fun i hi => hpos i (Finset.mem_of_mem_erase hi))
    simpa using this
  have h0 := hpos z hz
  nlinarith

lemma not_mem_small (S : Finset ℕ) (hS : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (z : ℕ) (hz : z ∈ S) : 1500 < z := by
  have h := factor_le S hS hprod z hz
  have h2 := (hS z hz).2
  have h' : ((S.card : ℚ) + 3) ≤ (z : ℚ) := by exact_mod_cast h2
  rw [div_le_div_iff₀ (by linarith) (by norm_num)] at h
  have : (0:ℚ) ≤ S.card := by positivity
  by_contra hc
  push Not at hc
  have : (z:ℚ) ≤ 1500 := by exact_mod_cast hc
  nlinarith

lemma simple_fac {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) (hns : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have h1 := hp.factorization_pos_of_dvd hn0 hpn
  by_contra hc
  exact hns ((hp.pow_dvd_iff_le_factorization hn0).2 (by omega))

lemma kdiv {n p q k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hpn : p ∣ n)
    (c : n.factorization p % (2 * k) = k) (hq : q ∣ p ^ k + 1) (hq2 : Nat.Coprime q 2) : q ∣ n :=
  Nat.Coprime.dvd_of_dvd_mul_left hq2 (hq.trans ((pow_odd_dvd c).trans (key hn hp hpn)))

lemma kills1 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (pp1 : Nat.Prime 2478250459649)
    (d1 : 2478250459649 ∣ n) (he1 : Even (n.factorization 2478250459649))
    (k17 : ¬ 17 ∣ n) (k97 : ¬ 97 ∣ n) (k79 : ¬ 79 ∣ n) (s313 : 313 ∣ n → 157 ∣ n)
    (s157 : 157 ∣ n → 79 ∣ n) : n.factorization 2478250459649 % 16 = 0 := by
  obtain ⟨r1, hr1⟩ := he1
  rcases (by omega : n.factorization 2478250459649 % (2 * 2) = 2 ∨
      n.factorization 2478250459649 % (2 * 4) = 4 ∨
      n.factorization 2478250459649 % (2 * 8) = 8 ∨ n.factorization 2478250459649 % 16 = 0)
    with c | c | c | c1
  · exact absurd (s157 (s313 (kdiv hn pp1 d1 c (by norm_num) (by norm_num)))) k79
  · exact absurd (kdiv hn pp1 d1 c (by norm_num) (by norm_num)) k17
  · exact absurd (kdiv hn pp1 d1 c (by norm_num) (by norm_num)) k97
  · exact c1

lemma kills2 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hSdef : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hSb : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp2 : 9113387193240421672340993 ∈ S)
    (he2 : Even (n.factorization 9113387193240421672340993)) (k17 : ¬ 17 ∣ n) (k97 : ¬ 97 ∣ n) :
      (n.factorization 9113387193240421672340993 % 16 = 8 ∨
        n.factorization 9113387193240421672340993 % 32 = 0) := by
  have pp2 : Nat.Prime 9113387193240421672340993 := ((hSdef _).1 hp2).1
  have d2 : 9113387193240421672340993 ∣ n :=
    dvd_trans (dvd_pow_self _ two_ne_zero) ((hSdef _).1 hp2).2.2
  obtain ⟨r2, hr2⟩ := he2
  rcases (by omega : n.factorization 9113387193240421672340993 % (2 * 2) = 2 ∨
      n.factorization 9113387193240421672340993 % (2 * 4) = 4 ∨
      n.factorization 9113387193240421672340993 % 16 = 8 ∨
      n.factorization 9113387193240421672340993 % (2 * 16) = 16 ∨
      n.factorization 9113387193240421672340993 % 32 = 0)
    with c | c | c | c | c
  · exfalso
    have h25' : 25 ∣ n := kdiv hn pp2 d2 c (by norm_num) (by norm_num)
    have h25 : 5 ^ 2 ∣ n := by norm_num; exact h25'
    have := (hSb 5 ((hSdef 5).2 ⟨by norm_num, by norm_num, h25⟩)).1
    norm_num at this
  · exact absurd (kdiv hn pp2 d2 c (by norm_num) (by norm_num)) k17
  · exact Or.inl c
  · exact absurd (kdiv hn pp2 d2 c (by norm_num) (by norm_num)) k97
  · exact Or.inr c

lemma chain (n q : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hSdef : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hSb : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hq : q.Prime) (hq2 : q ≠ 2) (hl : q ≤ 1500) (hd : q ∣ n) : 1 + q ∣ 2 * n := by
  have hf : n.factorization q = 1 := simple_fac hq hd hn.2.ne' (fun h2 => by
    have := not_mem_small S hSb hprod q ((hSdef q).2 ⟨hq, hq2, h2⟩)
    omega)
  have := key hn hq hd
  rwa [hf, pow_one] at this

lemma c313 (n : ℕ) (h : 1 + 313 ∣ 2 * n) : 157 ∣ n :=
  Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (by simpa using h)

lemma c157 (n : ℕ) (h : 1 + 157 ∣ 2 * n) : 79 ∣ n :=
  Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (by simpa using h)

lemma wl (n q : ℕ)
    (hwl : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hq : q.Prime) (hl : q < 152) (a : q ≠ 2) (b : q ≠ 3) (c : q ≠ 5) (d : q ≠ 7) (e : q ≠ 19)
    (f : q ≠ 31) : ¬ q ∣ n := by
  intro hd
  rcases hwl q hq hd hl with h | h | h | h | h | h <;> contradiction

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hsq S hSdef hSb hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hwl h223 h32 h65 hf65 hp1 hp2 he1 he2
  have pp1 : Nat.Prime 2478250459649 := ((hSdef _).1 hp1).1
  have d1 : 2478250459649 ∣ n := dvd_trans (dvd_pow_self _ two_ne_zero) ((hSdef _).1 hp1).2.2
  have k17 : ¬ 17 ∣ n := wl n 17 hwl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k97 : ¬ 97 ∣ n := wl n 97 hwl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k79 : ¬ 79 ∣ n := wl n 79 hwl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s313 : 313 ∣ n → 157 ∣ n := fun h =>
    c313 n (chain n 313 hn S hSdef hSb hprod (by norm_num) (by norm_num) (by norm_num) h)
  have s157 : 157 ∣ n → 79 ∣ n := fun h =>
    c157 n (chain n 157 hn S hSdef hSb hprod (by norm_num) (by norm_num) (by norm_num) h)
  have c1 := kills1 n hn pp1 d1 he1 k17 k97 k79 s313 s157
  rcases kills2 n hn S hSdef hSb hp2 he2 k17 k97 with c | c
  · exact le_max_of_le_left (hA1 n hn hsq S hSdef hSb hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hwl
      h223 h32 h65 hf65 hp1 hp2 he1 he2 c1 c)
  · exact le_max_of_le_right (hA2 n hn hsq S hSdef hSb hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hwl
      h223 h32 h65 hf65 hp1 hp2 he1 he2 c1 c)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2
