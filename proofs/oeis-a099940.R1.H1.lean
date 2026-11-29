import OMAReductions.R_oeis_a099940_R1

namespace A099940H1

open OMA.S_oeis_a099940 OMA.R_oeis_a099940_R1

lemma mem_erase2 {T : Finset ℕ} {i m x : ℕ} (hx : x ∈ T) (h : ¬(x = i ∨ x = m)) :
    x ∈ (T.erase i).erase m := by
  simp only [Finset.mem_erase]
  tauto

lemma pair_dvd_prod {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    x * y ∣ ∏ j ∈ S, j := by
  have := Finset.prod_dvd_prod_of_subset {x, y} S (fun j => j) (by simp [Finset.insert_subset_iff, *])
  rwa [Finset.prod_pair hxy] at this

/-- Two distinct multiples of `q` cannot both be among `i` and `n - i`. -/
lemma not_both {n q i x y : ℕ} (hqn : ¬ q ∣ n) (hin : i ≤ n) (hx : q ∣ x) (hy : q ∣ y)
    (hxy : x ≠ y) (ox : x = i ∨ x = n - i) : ¬(y = i ∨ y = n - i) := fun oy =>
  hqn (by rw [show n = x + y by omega]; exact dvd_add hx hy)

/-- Three distinct multiples of `q` among the totatives, whose pairwise products are
divisible by `q ^ k`, cover every term. -/
lemma term_of_three {n q k a b c : ℕ} (hqn : ¬ q ∣ n) (ha : a ∈ totatives n)
    (hb : b ∈ totatives n) (hc : c ∈ totatives n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hqa : q ∣ a) (hqb : q ∣ b) (hqc : q ∣ c)
    (h1 : q ^ k ∣ a * b) (h2 : q ^ k ∣ a * c) (h3 : q ^ k ∣ b * c)
    {i : ℕ} (hi : i ∈ totatives n) :
    q ^ k ∣ ∏ j ∈ ((totatives n).erase i).erase (n - i), j := by
  have hin : i ≤ n := (mem_tot.mp hi).2.1
  by_cases oa : a = i ∨ a = n - i
  · exact h3.trans (pair_dvd_prod (mem_erase2 hb (not_both hqn hin hqa hqb hab oa))
      (mem_erase2 hc (not_both hqn hin hqa hqc hac oa)) hbc)
  by_cases ob : b = i ∨ b = n - i
  · exact h2.trans (pair_dvd_prod (mem_erase2 ha oa)
      (mem_erase2 hc (not_both hqn hin hqb hqc hbc ob)) hac)
  exact h1.trans (pair_dvd_prod (mem_erase2 ha oa) (mem_erase2 hb ob) hab)

lemma pow_mem_tot {n q e : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (he : e ≤ Nat.log q n) : q ^ e ∈ totatives n :=
  mem_tot.mpr ⟨Nat.one_le_pow _ _ hq.pos,
    (Nat.pow_le_pow_right hq.pos he).trans (Nat.pow_log_le_self q hn),
    (hq.coprime_iff_not_dvd.mpr hqn).pow_left e⟩

lemma exists_prime_dvd_sub_one {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hqphi : q ∣ n.totient) : ∃ p, p.Prime ∧ p ∣ n ∧ q ∣ p - 1 := by
  rw [Nat.totient_eq_prod_factorization hn] at hqphi
  obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finsuppProd_iff hq.prime).mp hqphi
  rw [Nat.support_factorization] at hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨p, hpp, hpn, ((Nat.Prime.dvd_mul hq).mp hdvd).resolve_left fun h => hqn ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow h)]

lemma extra {n q : ℕ} (hn : 17 ≤ n) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : ¬ q ∣ n)
    (hqphi : q ∣ n.totient) :
    ∃ x ∈ totatives n, q ∣ x ∧ x ≠ q ∧ x ≠ q ^ 2 := by
  obtain ⟨p, hp, ⟨s, hs⟩, t, ht⟩ := exists_prime_dvd_sub_one (by omega) hq hqn hqphi
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hq3 := hq.two_le
  have hp1 := hp.two_le
  have hp2q : 2 * q + 1 ≤ p := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t
      · omega
      · have := hp.eq_one_or_self_of_dvd 2 (by omega)
        omega
    · have := Nat.mul_le_mul_left q h
      omega
  have key : ∃ m, 2 ≤ m ∧ m ≠ q ∧ Nat.Coprime m n ∧ q * m ≤ n := by
    by_contra hc
    have H : ∀ a b, p ∣ a → p ∣ b → b < a → a < b + 7 → False := fun a b ha hb h1 h2 =>
      absurd (Nat.le_of_dvd (by omega) (Nat.dvd_sub ha hb)) (by omega)
    have g : ∀ m, 2 ≤ m → q * m ≤ n → Nat.Coprime m s → p ∣ m ∨ m = q := fun m h1 h2 h3 => by
      by_contra h
      exact hc ⟨m, h1, (not_or.1 h).2,
        hs ▸ Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.2 (not_or.1 h).1).symm h3, h2⟩
    have hb : ∀ m, m ≤ 2 * s → q * m ≤ n := fun m hm => by nlinarith
    rcases Nat.lt_or_ge s 3 with hs3 | hs3
    · interval_cases s
      · omega
      · rcases g 2 le_rfl (hb 2 le_rfl) (by decide) with h | h
        · exact H 2 0 h (dvd_zero p) (by omega) (by omega)
        · omega
      · rcases g 3 (by omega) (hb 3 (by omega)) (by decide) with h | rfl
        · exact H 3 0 h (dvd_zero p) (by omega) (by omega)
        · rcases g 5 (by omega) (by omega) (by decide) with h | h
          · exact H 5 0 h (dvd_zero p) (by omega) (by omega)
          · omega
    · have c2 : Nat.Coprime (s - 1) s := by
        have h : Nat.Coprime (s - 1) (s - 1 + 1) :=
          Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        rwa [Nat.sub_add_cancel (by omega)] at h
      have c3 : Nat.Coprime (2 * s - 1) s := by
        have h : Nat.Coprime ((s - 1) + s) s := Nat.coprime_add_self_left.mpr c2
        rwa [show s - 1 + s = 2 * s - 1 by omega] at h
      rcases g (s + 1) (by omega) (hb _ (by omega)) (by simp) with g1 | g1 <;>
        rcases g (s - 1) (by omega) (hb _ (by omega)) c2 with g2 | g2 <;>
        rcases g (2 * s - 1) (by omega) (hb _ (by omega)) c3 with g3 | g3
      all_goals
        first
        | omega
        | exact H _ _ g1 g2 (by omega) (by omega)
        | exact H _ _ (Dvd.dvd.mul_left g1 2) g3 (by omega) (by omega)
        | exact H _ _ g3 (Dvd.dvd.mul_left g2 2) (by omega) (by omega)
  obtain ⟨m, hm2, hmq, hmn', hmn⟩ := key
  exact ⟨q * m, mem_tot.mpr ⟨Nat.mul_pos hq.pos (by omega), hmn,
    Nat.Coprime.mul_left (hq.coprime_iff_not_dvd.2 hqn) hmn'⟩, dvd_mul_right q m,
    fun h => by nlinarith, fun h => hmq (Nat.eq_of_mul_eq_mul_left hq.pos (h.trans (sq q)))⟩

theorem main_H1 : OMA.R_oeis_a099940_R1.H1 := by
  intro n q k hn hq hqn hk
  by_cases hsmall : n ≤ 16
  · interval_cases n <;> exact dvd_trans hk (by decide +kernel)
  push_neg at hsmall
  have hn0 : n ≠ 0 := by omega
  obtain _ | k := k
  · simp
  apply Finset.dvd_sum
  intro i hi
  have hkE : k + 1 ≤ Nat.log q n := Nat.le_log_of_pow_le hq.one_lt
    ((Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hk).trans (Nat.totient_le n))
  have hne : ∀ a b : ℕ, a ≠ b → q ^ a ≠ q ^ b := fun a b h h' =>
    h (Nat.pow_right_injective hq.two_le h')
  rcases Nat.lt_or_ge (Nat.log q n) 3 with hE3 | hE3
  · -- small logarithm: q is odd
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.le_log_of_pow_le (x := 3) one_lt_two (by omega : 2 ^ 3 ≤ n)
      omega
    obtain ⟨x, hx, hqx, hxq, hxq2⟩ :=
      extra hsmall hq hq2 hqn (dvd_trans (dvd_pow_self q k.succ_ne_zero) hk)
    have hqT : q ∈ totatives n := by simpa using pow_mem_tot hn0 hq hqn (e := 1) (by omega)
    rcases Nat.lt_or_ge (Nat.log q n) 2 with hE2 | hE2
    · -- k = 0: one of `q`, `x` survives
      obtain rfl : k = 0 := by omega
      rw [zero_add, pow_one]
      by_cases oa : q = i ∨ q = n - i
      · exact hqx.trans (Finset.dvd_prod_of_mem _
          (mem_erase2 hx (not_both hqn (mem_tot.mp hi).2.1 dvd_rfl hqx (Ne.symm hxq) oa)))
      · exact Finset.dvd_prod_of_mem _ (mem_erase2 hqT oa)
    · have hk2 : q ^ (k + 1) ∣ q ^ 2 := Nat.pow_dvd_pow q (by omega)
      exact term_of_three (a := q) (b := q ^ 2) (c := x) hqn hqT
        (pow_mem_tot hn0 hq hqn (by omega)) hx (by simpa using hne 1 2 (by omega)) (Ne.symm hxq)
        (Ne.symm hxq2) dvd_rfl (dvd_pow_self q two_ne_zero) hqx (hk2.trans (dvd_mul_left _ _))
        (hk2.trans (sq q ▸ mul_dvd_mul_left q hqx)) (hk2.trans (dvd_mul_right _ _)) hi
  · -- three powers of q
    refine term_of_three hqn (pow_mem_tot hn0 hq hqn le_rfl)
      (pow_mem_tot hn0 hq hqn (e := Nat.log q n - 1) (by omega))
      (pow_mem_tot hn0 hq hqn (e := Nat.log q n - 2) (by omega)) (hne _ _ (by omega))
      (hne _ _ (by omega)) (hne _ _ (by omega)) (dvd_pow_self q (by omega))
      (dvd_pow_self q (by omega)) (dvd_pow_self q (by omega)) ?_ ?_ ?_ hi <;>
    rw [← pow_add] <;> exact Nat.pow_dvd_pow q (by omega)

end A099940H1

theorem OMA.solution : OMA.R_oeis_a099940_R1.H1 := A099940H1.main_H1
