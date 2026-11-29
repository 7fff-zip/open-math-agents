import OMAStatements.S_oeis_a381054
import Mathlib

open OMA.S_oeis_a381054

theorem OMA.dd_close (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y)
    (h : x ^ 2 + y ^ 2 + 1 < 2 * x * y + 2 * x + 2 * y) : dd (x * y) = x := by
  unfold OMA.S_oeis_a381054.dd
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, hne⟩, hsq⟩ := hd
    show d ≤ x
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨e, he⟩ := hdvd
    have hd0 : 0 < d := by omega
    have hde : d ≤ e := by
      rw [he] at hsq
      exact Nat.le_of_mul_le_mul_left hsq hd0
    have hey : e < y := by
      by_contra hq
      rw [not_lt] at hq
      have h1 : x * y < d * y := Nat.mul_lt_mul_of_pos_right hcon (by omega)
      have h2 : d * y ≤ d * e := Nat.mul_le_mul_left d hq
      omega
    obtain ⟨i, rfl⟩ : ∃ i, d = x + i + 1 := ⟨d - x - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, e = x + i + 1 + m := ⟨e - (x + i + 1), by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, y = x + i + 1 + m + c + 1 := ⟨y - (x + i + 1 + m) - 1, by omega⟩
    have hci : i < c := by
      by_contra hh
      rw [not_lt] at hh
      nlinarith [Nat.mul_le_mul_left x hh]
    obtain ⟨g, rfl⟩ : ∃ g, c = i + 1 + g := ⟨c - i - 1, by omega⟩
    nlinarith [Nat.zero_le (m * m), Nat.zero_le (x * g), Nat.zero_le (g * i), Nat.zero_le (g * m),
      Nat.zero_le (g * g)]
  · exact Finset.le_sup (f := id) (Finset.mem_filter.2
      ⟨Nat.mem_divisors.2 ⟨dvd_mul_right x y, (Nat.mul_pos hx (Nat.lt_of_lt_of_le hx hxy)).ne'⟩, Nat.mul_le_mul_left x hxy⟩)

theorem OMA.cond_core (n k x y r : ℕ) (hx : r ^ 2 ≤ x) (hxx : x < (r + 1) ^ 2)
    (hy : (r + 1) ^ 2 ≤ y) (hyy : y < (r + 2) ^ 2) (hpos : 0 < x)
    (hclose : x ^ 2 + y ^ 2 + 1 < 2 * x * y + 2 * x + 2 * y)
    (h : n * k = x * y) : Cond n k := by
  have hxy : x ≤ y := le_of_lt (lt_of_lt_of_le hxx hy)
  have h1 : Nat.sqrt y = r + 1 := (Nat.eq_sqrt'.2 ⟨hy, hyy⟩).symm
  have h2 : Nat.sqrt x = r := (Nat.eq_sqrt'.2 ⟨hx, hxx⟩).symm
  unfold OMA.S_oeis_a381054.Cond
  rw [h, OMA.dd_close x y hpos hxy hclose, Nat.mul_div_cancel_left y hpos, h1, h2]
  push_cast
  ring

theorem OMA.key (n k x y r : ℕ) (h1 : x < (r + 1) ^ 2) (h2 : (r + 1) ^ 2 ≤ y)
    (h3 : y ≤ x + 2 * r) (h4 : r + 2 ≤ Nat.sqrt n) (h : n * k = x * y) :
    0 < k ∧ k < (Nat.sqrt n - 1) ^ 2 ∧ Cond n k := by
  have hx : r ^ 2 + 1 ≤ x := by nlinarith
  have hyy : y < (r + 2) ^ 2 := by nlinarith
  have hn : (r + 2) ^ 2 ≤ n := Nat.le_sqrt'.1 h4
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by nlinarith
  have hyn : y ≤ n := by omega
  have hclose : x ^ 2 + y ^ 2 + 1 < 2 * x * y + 2 * x + 2 * y := by
    obtain ⟨c, rfl⟩ : ∃ c, y = x + c := ⟨y - x, by omega⟩
    have hc : c ≤ 2 * r := by omega
    nlinarith [Nat.mul_le_mul hc hc]
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      rw [Nat.mul_zero] at h
      have := Nat.mul_pos hx0 hy0
      omega
    · exact hk
  · have hlt : n * k < n * (r + 1) ^ 2 := by
      rw [h]
      calc x * y < (r + 1) ^ 2 * y := Nat.mul_lt_mul_of_pos_right h1 hy0
        _ ≤ (r + 1) ^ 2 * n := Nat.mul_le_mul_left _ hyn
        _ = n * (r + 1) ^ 2 := Nat.mul_comm _ _
    have hk : k < (r + 1) ^ 2 := Nat.lt_of_mul_lt_mul_left hlt
    have hle : r + 1 ≤ Nat.sqrt n - 1 := by omega
    exact lt_of_lt_of_le hk (Nat.pow_le_pow_left hle 2)
  · exact OMA.cond_core n k x y r (by omega) h1 h2 hyy hx0 hclose h

theorem OMA.dd_prime_mul (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hkp : k < p) :
    dd (p * k) = k := by
  unfold OMA.S_oeis_a381054.dd
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, hne⟩, hsq⟩ := hd
    show d ≤ k
    by_cases hpd : p ∣ d
    · exfalso
      obtain ⟨j, rfl⟩ := hpd
      have hj : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [Nat.mul_zero, zero_dvd_iff] at hdvd
          exact absurd hdvd hne
        · exact hj
      have h1 : p * 1 * (p * 1) ≤ p * j * (p * j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left p hj) (Nat.mul_le_mul_left p hj)
      nlinarith [hp.pos]
    · have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).symm
      exact Nat.le_of_dvd hk (hcop.dvd_of_dvd_mul_left hdvd)
  · exact Finset.le_sup (f := id) (Finset.mem_filter.2
      ⟨Nat.mem_divisors.2 ⟨dvd_mul_left k p, (Nat.mul_pos hp.pos hk).ne'⟩, by nlinarith⟩)

theorem OMA.prime_case (p : ℕ) (hp : p.Prime) (h9 : 9 ≤ p) :
    a p = (Nat.sqrt p - 1) ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, Nat.sqrt p = s := ⟨_, rfl⟩
  have hs1 : s ^ 2 ≤ p := by rw [← hs]; exact Nat.sqrt_le' p
  have hs2 : p < (s + 1) ^ 2 := by rw [← hs]; exact Nat.lt_succ_sqrt' p
  have hs3 : 3 ≤ s := by
    by_contra hcon
    rw [not_le] at hcon
    have : (s + 1) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hcond : ∀ k, 0 < k → k < p → (Cond p k ↔ Nat.sqrt k = m) := by
    intro k hk hkp
    unfold OMA.S_oeis_a381054.Cond
    rw [OMA.dd_prime_mul p k hp hk hkp, Nat.mul_div_cancel _ hk, hs]
    constructor <;> intro h <;> omega
  have hmem : (m ^ 2) ∈ {k : ℕ | 0 < k ∧ Cond p k} := by
    have hm0 : 0 < m ^ 2 := pow_pos (by omega) 2
    refine ⟨hm0, ?_⟩
    rw [hcond (m ^ 2) hm0 (by nlinarith)]
    exact Nat.sqrt_eq' m
  rw [hs]
  show sInf {k : ℕ | 0 < k ∧ Cond p k} = (m + 1 - 1) ^ 2
  rw [Nat.add_sub_cancel]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro k ⟨hk, hc⟩
    by_contra hlt
    rw [not_le] at hlt
    have hkp : k < p := by nlinarith
    rw [hcond k hk hkp] at hc
    have : Nat.sqrt k < m := Nat.sqrt_lt'.2 hlt
    omega

theorem OMA.aux_ineq (u v : ℕ) (h3 : 3 ≤ u) (hB : 9 * u < v) :
    3 * (u + 1) ^ 2 + 3 * v + 24 ≤ 2 * (u * v) := by
  obtain ⟨a, rfl⟩ : ∃ a, u = a + 3 := ⟨u - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = 9 * (a + 3) + 1 + b := ⟨v - (9 * (a + 3) + 1), by omega⟩
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * a)]

theorem OMA.aux_bal (u v : ℕ) (h6 : 6 ≤ u) (huv : u ≤ v) (hB : v ≤ 9 * u) :
    (u + v + 12) ^ 2 ≤ 16 * (u * v) := by
  obtain ⟨a, rfl⟩ : ∃ a, u = a + 6 := ⟨u - 6, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = a + 6 + b := ⟨v - (a + 6), by omega⟩
  have hb : b ≤ 8 * a + 48 := by omega
  nlinarith [Nat.mul_le_mul_right b hb, Nat.zero_le (a * b), Nat.zero_le (a * a)]

theorem OMA.composite_big (u v : ℕ) (hu : 2 ≤ u) (huv : u ≤ v) (hn : 226 ≤ u * v) :
    ∃ k, 0 < k ∧ k < (Nat.sqrt (u * v) - 1) ^ 2 ∧ Cond (u * v) k := by
  obtain ⟨s, hs⟩ : ∃ s, Nat.sqrt (u * v) = s := ⟨_, rfl⟩
  have hs1 : s ^ 2 ≤ u * v := by rw [← hs]; exact Nat.sqrt_le' _
  have hs2 : u * v < (s + 1) ^ 2 := by rw [← hs]; exact Nat.lt_succ_sqrt' _
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by omega
  by_cases hB : 9 * u < v
  · obtain ⟨j, hj⟩ : ∃ j, j = (u + 1) ^ 2 / v + 1 := ⟨_, rfl⟩
    have hw1 : (u + 1) ^ 2 < v * j := by rw [hj]; exact Nat.lt_mul_div_succ _ hv0
    have hw2 : v * j ≤ (u + 1) ^ 2 + v := by
      rw [hj, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    obtain ⟨r, hr⟩ : ∃ r, Nat.sqrt (v * j) = r := ⟨_, rfl⟩
    have hr1 : r ^ 2 ≤ v * j := by rw [← hr]; exact Nat.sqrt_le' _
    have hr2 : v * j < (r + 1) ^ 2 := by rw [← hr]; exact Nat.lt_succ_sqrt' _
    have hru : u + 1 ≤ r := by rw [← hr]; exact Nat.le_sqrt'.2 (le_of_lt hw1)
    have hrn : (r + 2) ^ 2 ≤ u * v := by
      have h5 : 2 * (r + 2) ^ 2 ≤ 3 * r ^ 2 + 24 := by
        nlinarith [sq_nonneg ((r : ℤ) - 4)]
      have h6 : 3 * (u + 1) ^ 2 + 3 * v + 24 ≤ 2 * (u * v) := by
        rcases Nat.lt_or_ge u 3 with h3 | h3
        · have h2 : u = 2 := by omega
          subst h2
          omega
        · exact OMA.aux_ineq u v h3 hB
      nlinarith
    have hrs : r + 2 ≤ Nat.sqrt (u * v) := Nat.le_sqrt'.2 hrn
    by_cases hd : r ^ 2 + u ≤ v * j
    · obtain ⟨q, hq⟩ : ∃ q, q = (r ^ 2 + 2 * r) / u := ⟨_, rfl⟩
      have hq1 : u * q ≤ r ^ 2 + 2 * r := by rw [hq]; exact Nat.mul_div_le _ _
      have hq2 : r ^ 2 + 2 * r < u * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ _ hu0
      have e1 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      have e2 : u * (q + 1) = u * q + u := by ring
      exact ⟨_, OMA.key (u * v) (j * (q + 1)) (v * j) (u * (q + 1)) r hr2 (by omega) (by omega)
        hrs (by ring)⟩
    · rw [not_le] at hd
      obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, q = (t ^ 2 + 2 * t) / u := ⟨_, rfl⟩
      have hq1 : u * q ≤ t ^ 2 + 2 * t := by rw [hq]; exact Nat.mul_div_le _ _
      have hq2 : t ^ 2 + 2 * t < u * (q + 1) := by rw [hq]; exact Nat.lt_mul_div_succ _ hu0
      have e1 : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
      have e2 : u * (q + 1) = u * q + u := by ring
      exact ⟨_, OMA.key (u * v) (q * j) (u * q) (v * j) t (by omega) hr1 (by omega)
        (by omega) (by ring)⟩
  · rw [not_lt] at hB
    have hu6 : 6 ≤ u := by
      by_contra hcon
      rw [not_le] at hcon
      have : u * v ≤ 5 * 45 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hs15 : 15 ≤ s := by
      by_contra hcon
      rw [not_le] at hcon
      have : (s + 1) ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
    have hsum : u + v ≤ 4 * r := by
      have h16 : (u + v + 12) ^ 2 ≤ 16 * (u * v) := OMA.aux_bal u v hu6 huv hB
      by_contra hcon
      rw [not_le] at hcon
      have : (4 * r + 13) ^ 2 ≤ (u + v + 12) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    obtain ⟨Tm, hTm⟩ : ∃ Tm, Tm = r ^ 2 + 2 * r := ⟨_, rfl⟩
    obtain ⟨qa, hqa⟩ : ∃ q, q = Tm / u := ⟨_, rfl⟩
    obtain ⟨qb, hqb⟩ : ∃ q, q = Tm / v := ⟨_, rfl⟩
    have ha1 : u * qa ≤ Tm := by rw [hqa]; exact Nat.mul_div_le _ _
    have ha2 : Tm < u * (qa + 1) := by rw [hqa]; exact Nat.lt_mul_div_succ _ hu0
    have hb1 : v * qb ≤ Tm := by rw [hqb]; exact Nat.mul_div_le _ _
    have hb2 : Tm < v * (qb + 1) := by rw [hqb]; exact Nat.lt_mul_div_succ _ hv0
    have hT : (r + 1) ^ 2 = Tm + 1 := by rw [hTm]; ring
    have e1 : u * (qa + 1) = u * qa + u := by ring
    have e2 : v * (qb + 1) = v * qb + v := by ring
    by_cases hc : v * (qb + 1) ≤ u * qa + 2 * r
    · exact ⟨_, OMA.key (u * v) (qa * (qb + 1)) (u * qa) (v * (qb + 1)) r (by omega) (by omega) hc
        hs.ge (by ring)⟩
    · rw [not_le] at hc
      exact ⟨_, OMA.key (u * v) (qb * (qa + 1)) (v * qb) (u * (qa + 1)) r (by omega) (by omega)
        (by omega) hs.ge (by ring)⟩
def OMA.certTbl : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 1, 3, 6, 3),
  (1, 1, 2, 5, 3), (0, 0, 0, 0, 0), (1, 1, 3, 4, 3), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0),
  (1, 1, 3, 5, 3), (5, 2, 8, 10, 4), (0, 0, 0, 0, 0), (1, 1, 3, 6, 4), (0, 0, 0, 0, 0),
  (3, 2, 6, 10, 4), (1, 1, 3, 7, 4), (3, 2, 6, 11, 4), (0, 0, 0, 0, 0), (3, 2, 8, 9, 4),
  (2, 2, 5, 10, 5), (4, 2, 8, 13, 5), (2, 2, 6, 9, 5), (3, 2, 7, 12, 5), (0, 0, 0, 0, 0),
  (2, 2, 6, 10, 5), (0, 0, 0, 0, 0), (3, 2, 8, 12, 5), (2, 2, 6, 11, 5), (5, 3, 10, 17, 5),
  (2, 2, 7, 10, 5), (2, 2, 8, 9, 6), (0, 0, 0, 0, 0), (6, 3, 12, 19, 6), (6, 3, 13, 18, 6),
  (2, 2, 8, 10, 6), (0, 0, 0, 0, 0), (2, 2, 7, 12, 6), (0, 0, 0, 0, 0), (2, 2, 8, 11, 6),
  (1, 2, 5, 9, 6), (13, 4, 23, 26, 6), (0, 0, 0, 0, 0), (2, 2, 8, 12, 6), (6, 3, 14, 21, 7),
  (1, 2, 5, 10, 7), (4, 3, 12, 17, 7), (2, 2, 8, 13, 7), (0, 0, 0, 0, 0), (1, 2, 6, 9, 7),
  (6, 3, 15, 22, 7), (2, 2, 8, 14, 7), (4, 3, 12, 19, 7), (10, 4, 20, 29, 7), (0, 0, 0, 0, 0),
  (1, 2, 6, 10, 7), (0, 0, 0, 0, 0), (11, 4, 22, 31, 7), (1, 2, 7, 9, 7), (3, 3, 12, 16, 8),
  (4, 3, 13, 20, 8), (1, 2, 6, 11, 8), (0, 0, 0, 0, 0), (3, 3, 12, 17, 8), (5, 3, 15, 23, 8),
  (1, 2, 7, 10, 8), (0, 0, 0, 0, 0), (1, 2, 8, 9, 8), (0, 0, 0, 0, 0), (13, 5, 26, 37, 8),
  (4, 3, 15, 20, 8), (3, 3, 12, 19, 8), (1, 2, 7, 11, 8), (3, 3, 13, 18, 8), (0, 0, 0, 0, 0),
  (1, 2, 8, 10, 8), (6, 4, 18, 27, 9), (15, 5, 30, 41, 9), (0, 0, 0, 0, 0), (1, 2, 7, 12, 9),
  (2, 3, 10, 17, 9), (16, 5, 32, 43, 9), (7, 4, 21, 29, 9), (1, 2, 8, 11, 9), (0, 0, 0, 0, 0),
  (3, 3, 15, 18, 9), (1, 2, 7, 13, 9), (7, 4, 23, 28, 9), (7, 4, 21, 31, 9), (25, 6, 47, 50, 9),
  (3, 3, 15, 19, 9), (1, 2, 8, 12, 9), (0, 0, 0, 0, 0), (3, 3, 14, 21, 9), (2, 3, 11, 18, 9),
  (3, 3, 15, 20, 10), (0, 0, 0, 0, 0), (2, 3, 12, 17, 10), (0, 0, 0, 0, 0), (1, 2, 8, 13, 10),
  (3, 3, 15, 21, 10), (20, 6, 40, 53, 10), (0, 0, 0, 0, 0), (2, 3, 12, 18, 10), (0, 0, 0, 0, 0),
  (3, 3, 15, 22, 10), (9, 5, 27, 37, 10), (1, 2, 8, 14, 10), (0, 0, 0, 0, 0),
  (2, 3, 12, 19, 10), (3, 3, 15, 23, 10), (5, 4, 20, 29, 10), (2, 3, 13, 18, 10),
  (23, 6, 46, 59, 10), (2, 3, 14, 17, 10), (2, 3, 15, 16, 10), (12, 5, 33, 44, 11),
  (24, 6, 48, 61, 11), (10, 5, 30, 41, 11), (6, 4, 24, 31, 11), (4, 4, 20, 25, 11),
  (2, 3, 14, 18, 11), (0, 0, 0, 0, 0), (6, 4, 24, 32, 11), (11, 5, 33, 43, 11),
  (2, 3, 13, 20, 11), (0, 0, 0, 0, 0), (5, 4, 22, 30, 11), (2, 3, 14, 19, 11),
  (26, 7, 52, 67, 11), (2, 3, 15, 18, 11), (6, 4, 24, 34, 11), (0, 0, 0, 0, 0),
  (5, 4, 23, 30, 11), (0, 0, 0, 0, 0), (2, 3, 14, 20, 11), (17, 6, 47, 51, 11),
  (28, 7, 56, 71, 11), (4, 4, 22, 26, 11), (5, 4, 24, 30, 12), (4, 4, 20, 29, 12),
  (29, 7, 58, 73, 12), (2, 3, 14, 21, 12), (7, 5, 28, 37, 12), (0, 0, 0, 0, 0),
  (2, 3, 15, 20, 12), (0, 0, 0, 0, 0), (7, 5, 28, 38, 12), (8, 5, 34, 36, 12),
  (2, 3, 14, 22, 12), (8, 5, 31, 40, 12), (3, 4, 18, 26, 12), (0, 0, 0, 0, 0),
  (41, 8, 79, 82, 12), (14, 6, 42, 53, 12), (1, 3, 10, 16, 12), (4, 4, 23, 28, 12),
  (3, 4, 18, 27, 12), (0, 0, 0, 0, 0), (8, 5, 32, 41, 12), (2, 3, 15, 22, 12),
  (33, 8, 66, 83, 12), (0, 0, 0, 0, 0), (4, 4, 24, 28, 12), (12, 6, 39, 52, 13),
  (1, 3, 10, 17, 13), (3, 4, 19, 27, 13), (8, 5, 32, 43, 13), (0, 0, 0, 0, 0),
  (4, 4, 24, 29, 13), (3, 4, 21, 25, 13), (1, 3, 11, 16, 13), (15, 6, 45, 59, 13),
  (36, 8, 72, 89, 13), (0, 0, 0, 0, 0), (3, 4, 20, 27, 13), (0, 0, 0, 0, 0), (3, 4, 21, 26, 13),
  (16, 6, 48, 61, 13), (4, 4, 23, 32, 13), (6, 5, 30, 37, 13), (4, 4, 24, 31, 13),
  (1, 3, 11, 17, 13), (13, 6, 47, 52, 13), (3, 4, 21, 27, 13), (6, 5, 30, 38, 13),
  (0, 0, 0, 0, 0), (1, 3, 12, 16, 13), (0, 0, 0, 0, 0), (40, 8, 80, 97, 13), (6, 5, 30, 39, 13),
  (3, 4, 21, 28, 14), (0, 0, 0, 0, 0), (1, 3, 11, 18, 14), (0, 0, 0, 0, 0), (3, 4, 24, 25, 14),
  (18, 7, 54, 67, 14), (41, 9, 82, 101, 14), (3, 4, 21, 29, 14), (1, 3, 12, 17, 14),
  (6, 5, 30, 41, 14), (42, 9, 84, 103, 14), (3, 4, 23, 27, 14), (1, 3, 13, 16, 14),
  (6, 5, 33, 38, 14), (3, 4, 21, 30, 14), (0, 0, 0, 0, 0), (10, 6, 40, 53, 14),
  (19, 7, 57, 71, 14), (44, 9, 88, 107, 14), (7, 5, 35, 43, 14), (1, 3, 12, 18, 14),
  (3, 4, 21, 31, 14), (45, 9, 90, 109, 14), (19, 7, 57, 73, 14), (3, 4, 22, 30, 14),
  (1, 3, 13, 17, 14), (5, 5, 30, 37, 14), (0, 0, 0, 0, 0), (1, 3, 14, 16, 14),
  (2, 4, 18, 25, 15)]

def OMA.cert (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ := OMA.certTbl.getD n (0, 0, 0, 0, 0)

def OMA.chk5 (n k r x y s : ℕ) : Bool :=
  decide (n * k = x * y) && decide (r ^ 2 ≤ x) && decide (x < (r + 1) ^ 2)
    && decide ((r + 1) ^ 2 ≤ y) && decide (y < (r + 2) ^ 2) && decide (0 < x)
    && decide (x ^ 2 + y ^ 2 + 1 < 2 * x * y + 2 * x + 2 * y)
    && decide (0 < k) && decide (s ^ 2 ≤ n) && decide (k < (s - 1) ^ 2)

def OMA.chk (n : ℕ) : Bool :=
  OMA.chk5 n (OMA.cert n).1 (OMA.cert n).2.1 (OMA.cert n).2.2.1 (OMA.cert n).2.2.2.1
    (OMA.cert n).2.2.2.2

theorem OMA.small_chk : ∀ u < 16, ∀ v < 113, (2 ≤ u ∧ u ≤ v ∧ 9 ≤ u * v ∧ u * v < 226 ∧
    u * v ≠ 14) → OMA.chk (u * v) = true := by
  decide +kernel

theorem OMA.small_spec (n : ℕ) (h : OMA.chk n = true) :
    ∃ k, 0 < k ∧ k < (Nat.sqrt n - 1) ^ 2 ∧ Cond n k := by
  unfold OMA.chk OMA.chk5 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨(OMA.cert n).1, h8, ?_, OMA.cond_core n _ _ _ _ h2 h3 h4 h5 h6 h7 h1⟩
  have hs : (OMA.cert n).2.2.2.2 ≤ Nat.sqrt n := Nat.le_sqrt'.2 h9
  exact lt_of_lt_of_le h10 (Nat.pow_le_pow_left (Nat.sub_le_sub_right hs 1) 2)

theorem OMA.case14 : ∃ k, 0 < k ∧ k < (Nat.sqrt 14 - 1) ^ 2 ∧ Cond 14 k := by
  have hs : Nat.sqrt 14 = 3 := (Nat.eq_sqrt'.2 ⟨by norm_num, by norm_num⟩).symm
  have h7 : Nat.sqrt 7 = 2 := (Nat.eq_sqrt'.2 ⟨by norm_num, by norm_num⟩).symm
  have h2 : Nat.sqrt 2 = 1 := (Nat.eq_sqrt'.2 ⟨by norm_num, by norm_num⟩).symm
  refine ⟨1, by norm_num, by rw [hs]; norm_num, ?_⟩
  unfold OMA.S_oeis_a381054.Cond
  have e : (14 : ℕ) * 1 = 7 * 2 := by norm_num
  rw [e, OMA.dd_prime_mul 7 2 (by norm_num) (by norm_num) (by norm_num),
    Nat.mul_div_cancel 7 (by norm_num : 0 < 2), h7, h2]
  norm_num

theorem OMA.composite_case (n : ℕ) (hn : 9 ≤ n) (hp : ¬ n.Prime) :
    ∃ k, 0 < k ∧ k < (Nat.sqrt n - 1) ^ 2 ∧ Cond n k := by
  have hn1 : n ≠ 1 := by omega
  have hup : (Nat.minFac n).Prime := Nat.minFac_prime hn1
  have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  obtain ⟨v, hv⟩ := Nat.minFac_dvd n
  obtain ⟨u, hu⟩ : ∃ u, Nat.minFac n = u := ⟨_, rfl⟩
  rw [hu] at hup hsq hv
  have hu2 : 2 ≤ u := hup.two_le
  have huv : u ≤ v := by
    rw [hv] at hsq
    have h1 : u * u ≤ u * v := by nlinarith
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  clear hu
  subst hv
  by_cases hbig : 226 ≤ u * v
  · exact OMA.composite_big u v hu2 huv hbig
  · rw [not_le] at hbig
    by_cases h14 : u * v = 14
    · rw [h14]
      exact OMA.case14
    · have hu16 : u < 16 := by nlinarith
      have hv113 : v < 113 := by nlinarith
      exact OMA.small_spec (u * v) (OMA.small_chk u hu16 v hv113 ⟨hu2, huv, hn, hbig, h14⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a381054.main := by
  intro n hn
  by_cases hp : n.Prime
  · have h := OMA.prime_case n hp hn
    refine ⟨⟨fun hlt => ?_, fun hnp => absurd hp hnp⟩, ⟨fun _ => hp, fun _ => h⟩⟩
    rw [h] at hlt
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨k, hk0, hkB, hc⟩ := OMA.composite_case n hn hp
    have hlt : a n < (Nat.sqrt n - 1) ^ 2 :=
      lt_of_le_of_lt (Nat.sInf_le (s := {k : ℕ | 0 < k ∧ Cond n k}) ⟨hk0, hc⟩) hkB
    refine ⟨⟨fun _ => hp, fun _ => hlt⟩, ⟨fun heq => ?_, fun h => absurd h hp⟩⟩
    rw [heq] at hlt
    exact absurd hlt (lt_irrefl _)
