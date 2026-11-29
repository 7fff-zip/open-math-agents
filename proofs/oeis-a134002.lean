import OMAStatements.S_oeis_a134002
import Mathlib

namespace OMA.P_oeis_a134002

private lemma sum_two_sq_mul {u v a b c d : ℕ}
    (hu : a ^ 2 + b ^ 2 = u) (hv : c ^ 2 + d ^ 2 = v) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = u * v := by
  refine ⟨Int.natAbs ((a : ℤ) * c - (b : ℤ) * d), a * d + b * c, ?_⟩
  zify
  rw [sq_abs]
  have hu' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (u : ℤ) := by exact_mod_cast hu
  have hv' : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (v : ℤ) := by exact_mod_cast hv
  rw [← hu', ← hv']
  ring

private lemma exists_sum_two_sq_of_prime_dvd {m : ℕ} (hm : 0 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ m → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨1, 0, by norm_num⟩
    · have hp : m.minFac.Prime := Nat.minFac_prime hm1
      have hpdvd : m.minFac ∣ m := Nat.minFac_dvd m
      obtain ⟨a, b, hab⟩ := hprime m.minFac hp hpdvd
      have hm_div_pos : 0 < m / m.minFac :=
        Nat.div_pos (Nat.le_of_dvd hm hpdvd) hp.pos
      have hm_div_lt : m / m.minFac < m := Nat.div_lt_self hm hp.one_lt
      have hprime' : ∀ q : ℕ, q.Prime → q ∣ m / m.minFac → ∃ x y : ℕ, x ^ 2 + y ^ 2 = q :=
        fun q hq hqd => hprime q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hpdvd))
      obtain ⟨c, d, hcd⟩ := ih (m / m.minFac) hm_div_lt hm_div_pos hprime'
      obtain ⟨x, y, hxy⟩ := sum_two_sq_mul hab hcd
      rw [Nat.mul_div_cancel' hpdvd] at hxy
      exact ⟨x, y, hxy⟩

private lemma prime_mod_four_ne_three_of_dvd {n p : ℕ} (hp : p.Prime)
    (h5 : ¬ 5 ∣ n) (hdvd : p ∣ n ^ 2 + (n + 5) ^ 2) :
    p % 4 ≠ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpn : ¬ p ∣ n := by
    intro hdiv
    have hsq1 : p ∣ n ^ 2 := dvd_pow hdiv (by decide)
    have hsq2 : p ∣ (n + 5) ^ 2 := (Nat.dvd_add_right hsq1).mp hdvd
    have h5n : p ∣ n + 5 := hp.dvd_of_dvd_pow hsq2
    have hp5 : p ∣ 5 := (Nat.dvd_add_right hdiv).mp h5n
    have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
    exact h5 (hp_eq ▸ hdiv)
  have hnz : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hsum : (n : ZMod p) ^ 2 + ((n + 5 : ℕ) : ZMod p) ^ 2 = 0 := by
    have h0 : ((n ^ 2 + (n + 5) ^ 2 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨((n + 5 : ℕ) : ZMod p) * (n : ZMod p)⁻¹, ?_⟩
    have h1 : ((n + 5 : ℕ) : ZMod p) ^ 2 = -((n : ZMod p) ^ 2) :=
      eq_neg_of_add_eq_zero_right hsum
    calc
      (-1 : ZMod p) = -((n : ZMod p) ^ 2) * ((n : ZMod p)⁻¹) ^ 2 := by
        rw [neg_mul, ← mul_pow, mul_inv_cancel₀ hnz, one_pow]
      _ = ((n + 5 : ℕ) : ZMod p) ^ 2 * ((n : ZMod p)⁻¹) ^ 2 := by rw [← h1]
      _ = (((n + 5 : ℕ) : ZMod p) * (n : ZMod p)⁻¹) *
            (((n + 5 : ℕ) : ZMod p) * (n : ZMod p)⁻¹) := by ring
  exact ZMod.exists_sq_eq_neg_one_iff.mp hsq

private lemma sum_sq_odd (n : ℕ) : (n ^ 2 + (n + 5) ^ 2) % 2 = 1 := by
  have h : n ^ 2 + (n + 5) ^ 2 = 2 * (n ^ 2 + 5 * n + 12) + 1 := by ring
  omega

private lemma not_five_dvd_sum_sq {n : ℕ} (h5 : ¬ 5 ∣ n) : ¬ 5 ∣ n ^ 2 + (n + 5) ^ 2 := by
  intro hdvd
  have hmod : (n ^ 2 + (n + 5) ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h1 : n ^ 2 + (n + 5) ^ 2 = 2 * n ^ 2 + 10 * n + 25 := by ring
  rw [h1] at hmod
  have hr : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have : n % 5 ≠ 0 := fun h0 => h5 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hsq : (2 * n ^ 2 + 10 * n + 25) % 5 = (2 * (n % 5) ^ 2) % 5 := by
    have hq : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
    have heq : 2 * n ^ 2 + 10 * n + 25 =
        2 * (n % 5) ^ 2 + 5 * (10 * (n / 5) ^ 2 + 4 * (n / 5) * (n % 5) + 2 * n + 5) := by
      nlinarith
    rw [heq, Nat.add_mul_mod_self_left]
  rw [hsq] at hmod
  rcases hr with h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod

private lemma odd_of_sq_add_sq_eq_two_mul_odd {A B N : ℕ}
    (hN : N % 2 = 1) (heq : A ^ 2 + B ^ 2 = 2 * N) :
    A % 2 = 1 ∧ B % 2 = 1 := by
  have hA : A ^ 2 % 4 = (A % 2) ^ 2 := by
    have h1 : A = 2 * (A / 2) + A % 2 := (Nat.div_add_mod A 2).symm
    have h2 : A ^ 2 = (A % 2) ^ 2 + 4 * ((A / 2) ^ 2 + (A / 2) * (A % 2)) := by nlinarith
    rw [h2, Nat.add_mul_mod_self_left]
    have : A % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (A % 2) <;> norm_num
  have hB : B ^ 2 % 4 = (B % 2) ^ 2 := by
    have h1 : B = 2 * (B / 2) + B % 2 := (Nat.div_add_mod B 2).symm
    have h2 : B ^ 2 = (B % 2) ^ 2 + 4 * ((B / 2) ^ 2 + (B / 2) * (B % 2)) := by nlinarith
    rw [h2, Nat.add_mul_mod_self_left]
    have : B % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (B % 2) <;> norm_num
  have hmod : (A ^ 2 + B ^ 2) % 4 = 2 := by omega
  rw [Nat.add_mod, hA, hB] at hmod
  have hA2 : A % 2 < 2 := Nat.mod_lt _ (by decide)
  have hB2 : B % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (A % 2) <;> interval_cases (B % 2) <;> simp_all

private lemma rep_from_ge_seven {n A B : ℕ}
    (hA7 : 7 ≤ A) (hB7 : 7 ≤ B) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (heq : A ^ 2 + B ^ 2 = 2 * (n ^ 2 + (n + 5) ^ 2)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5) := by
  refine ⟨(A - 5) / 2, (B - 5) / 2, by omega, by omega, ?_⟩
  have hA : 2 * ((A - 5) / 2) + 5 = A := by omega
  have hB : 2 * ((B - 5) / 2) + 5 = B := by omega
  nlinarith

private lemma rep_from_ne_five {n A B : ℕ} (hn : 0 < n)
    (hAB : A ≤ B) (hAne5 : A ≠ 5)
    (heq : A ^ 2 + B ^ 2 = 2 * (n ^ 2 + (n + 5) ^ 2)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5) := by
  have ⟨hAodd, hBodd⟩ := odd_of_sq_add_sq_eq_two_mul_odd (sum_sq_odd n) heq
  have h2N : 2 * (n ^ 2 + (n + 5) ^ 2) = 25 + (2 * n + 5) ^ 2 := by ring
  rw [h2N] at heq
  have hA7 : 7 ≤ A := by
    by_contra hlt
    have hA_le3 : A ≤ 3 := by omega
    have hB_gt : 2 * n + 5 < B := by nlinarith
    have hB_ge : 2 * n + 7 ≤ B := by omega
    nlinarith
  exact rep_from_ge_seven hA7 (le_trans hA7 hAB) hAodd hBodd (by linarith)

private lemma main_proved : ∀ n : ℕ, 0 < n →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n * (n + 5) = a * (a + 5) + b * (b + 5)) →
    Nat.Prime (n ^ 2 + (n + 5) ^ 2) := by
  intro n hn hnorep
  by_cases h5 : 5 ∣ n
  · exfalso
    obtain ⟨m, rfl⟩ := h5
    have hm : 0 < m := by omega
    apply hnorep
    refine ⟨3 * m + 1, 4 * m - 2, by omega, by omega, ?_⟩
    zify [show 2 ≤ 4 * m by omega]
    ring
  · set N := n ^ 2 + (n + 5) ^ 2 with hN_def
    have hN_odd : N % 2 = 1 := sum_sq_odd n
    have hN_ge : 37 ≤ N := by nlinarith
    have h5N : ¬ 5 ∣ N := not_five_dvd_sum_sq h5
    have hprime_sq : ∀ p : ℕ, p.Prime → p ∣ N → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
      intro p hp hpdvd
      have : Fact p.Prime := ⟨hp⟩
      exact Nat.Prime.sq_add_sq (prime_mod_four_ne_three_of_dvd hp h5 hpdvd)
    by_contra hnotprime
    apply hnorep
    by_cases hsqf : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ N
    · obtain ⟨q, hq, hq2⟩ := hsqf
      have hqdvd : q ∣ N := dvd_trans (dvd_pow_self q (by decide)) hq2
      have hq_ne2 : q ≠ 2 := by
        rintro rfl
        have := Nat.mod_eq_zero_of_dvd hqdvd
        omega
      have hq_ne5 : q ≠ 5 := by
        rintro rfl
        exact h5N hqdvd
      have hq_mod4 : q % 4 ≠ 3 := prime_mod_four_ne_three_of_dvd hq h5 hqdvd
      have hq7 : 7 ≤ q := by
        by_contra hlt
        have hq2' : 2 ≤ q := hq.two_le
        interval_cases q
        · exact hq_ne2 rfl
        · norm_num at hq_mod4
        · norm_num at hq
        · exact hq_ne5 rfl
        · norm_num at hq
      obtain ⟨m, hm_eq⟩ := hq2
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm_eq
        omega
      have hm_odd : m % 2 = 1 := by
        have : (q ^ 2 * m) % 2 = 1 := by rw [← hm_eq]; exact hN_odd
        have h1 : m % 2 < 2 := Nat.mod_lt _ (by decide)
        by_contra hme
        have hm0 : m % 2 = 0 := by omega
        have : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm0
        have : 2 ∣ q ^ 2 * m := dvd_mul_of_dvd_right this _
        omega
      obtain ⟨r, s, hrs⟩ := exists_sum_two_sq_of_prime_dvd hm_pos
        (fun p hp hpm => hprime_sq p hp (dvd_trans hpm ⟨q ^ 2, by linarith⟩))
      have hrne : r ≠ s := by
        rintro rfl
        have : m = 2 * r ^ 2 := by linarith
        omega
      set A := q * Int.natAbs ((s : ℤ) - (r : ℤ))
      set B := q * (r + s)
      have hdiff_pos : 1 ≤ Int.natAbs ((s : ℤ) - (r : ℤ)) := by
        have : ((s : ℤ) - (r : ℤ)) ≠ 0 := by omega
        exact Int.natAbs_pos.mpr this
      have hsum_pos : 1 ≤ r + s := by omega
      have hA7 : 7 ≤ A := by
        have : q ≤ A := Nat.le_mul_of_pos_right q hdiff_pos
        omega
      have hB7 : 7 ≤ B := by
        have : q ≤ B := Nat.le_mul_of_pos_right q hsum_pos
        omega
      have hAB_eq : A ^ 2 + B ^ 2 = 2 * N := by
        have hm' : (r : ℤ) ^ 2 + (s : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hrs
        have hN' : (N : ℤ) = (q : ℤ) ^ 2 * (m : ℤ) := by exact_mod_cast hm_eq
        zify [A, B]
        rw [mul_pow, mul_pow, sq_abs]
        rw [hN', ← hm']
        ring
      have ⟨hAodd, hBodd⟩ := odd_of_sq_add_sq_eq_two_mul_odd hN_odd hAB_eq
      exact rep_from_ge_seven hA7 hB7 hAodd hBodd hAB_eq
    · push Not at hsqf
      have hN_ne1 : N ≠ 1 := by omega
      set u := N.minFac
      have hu_prime : u.Prime := Nat.minFac_prime hN_ne1
      have hu_dvd : u ∣ N := Nat.minFac_dvd N
      set v := N / u
      have huv : u * v = N := Nat.mul_div_cancel' hu_dvd
      have hu_lt : u < N := by
        have hle : u ≤ N := Nat.le_of_dvd (by omega) hu_dvd
        have hne : u ≠ N := fun h => hnotprime (h ▸ hu_prime)
        omega
      have hv_gt1 : 1 < v := by
        by_contra hle
        have hv_le : v ≤ 1 := Nat.not_lt.mp hle
        have hv01 : v = 0 ∨ v = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hv_le
        rcases hv01 with h0 | h1
        · rw [h0, mul_zero] at huv; omega
        · rw [h1, mul_one] at huv; omega
      have hu_odd : u % 2 = 1 := by
        have : u ∣ N := hu_dvd
        by_contra h
        have hu2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
        have : 2 ∣ N := dvd_trans hu2 hu_dvd
        omega
      have hv_odd : v % 2 = 1 := by
        have hvd : v ∣ N := ⟨u, by linarith⟩
        by_contra h
        have hv2 : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
        have : 2 ∣ N := dvd_trans hv2 hvd
        omega
      obtain ⟨r, s, hrs⟩ := hprime_sq u hu_prime hu_dvd
      obtain ⟨t, w, htw⟩ := exists_sum_two_sq_of_prime_dvd (by omega : 0 < v)
        (fun p hp hpv => hprime_sq p hp (dvd_trans hpv ⟨u, by linarith⟩))
      have hnot_sq : ∀ d : ℕ, 1 < d → d ∣ N → ∀ k : ℕ, k ^ 2 ≠ d := by
        intro d hd1 hdN k hkd
        have hk1 : k ≠ 1 := by
          rintro rfl; norm_num at hkd; omega
        have hk0 : k ≠ 0 := by
          rintro rfl; norm_num at hkd; omega
        have hqp : k.minFac.Prime := Nat.minFac_prime hk1
        have hq2 : k.minFac ^ 2 ∣ N :=
          dvd_trans (pow_dvd_pow_of_dvd (Nat.minFac_dvd k) 2) (hkd ▸ hdN)
        exact hsqf k.minFac hqp hq2
      have hr0 : 0 < r := by
        by_contra h; have hr : r = 0 := by omega
        rw [hr] at hrs; exact hnot_sq u hu_prime.one_lt hu_dvd s (by linarith)
      have hs0 : 0 < s := by
        by_contra h; have hs : s = 0 := by omega
        rw [hs] at hrs; exact hnot_sq u hu_prime.one_lt hu_dvd r (by linarith)
      have ht0 : 0 < t := by
        by_contra h; have ht : t = 0 := by omega
        rw [ht] at htw; exact hnot_sq v hv_gt1 ⟨u, by linarith⟩ w (by linarith)
      have hw0 : 0 < w := by
        by_contra h; have hw : w = 0 := by omega
        rw [hw] at htw; exact hnot_sq v hv_gt1 ⟨u, by linarith⟩ t (by linarith)
      have hrs_ne : r ≠ s := by
        rintro rfl
        have h2 : u = 2 * r ^ 2 := by linarith
        omega
      have htw_ne : t ≠ w := by
        rintro rfl
        have h2 : v = 2 * t ^ 2 := by linarith
        omega
      set X1 := Int.natAbs ((r : ℤ) * t - (s : ℤ) * w)
      set Y1 := r * w + s * t
      set X2 := r * t + s * w
      set Y2 := Int.natAbs ((r : ℤ) * w - (s : ℤ) * t)
      have hXY1 : X1 ^ 2 + Y1 ^ 2 = N := by
        have hu' : (r : ℤ) ^ 2 + (s : ℤ) ^ 2 = (u : ℤ) := by exact_mod_cast hrs
        have hv' : (t : ℤ) ^ 2 + (w : ℤ) ^ 2 = (v : ℤ) := by exact_mod_cast htw
        have hN' : (N : ℤ) = (u : ℤ) * (v : ℤ) := by exact_mod_cast huv.symm
        zify [X1, Y1]
        rw [sq_abs, hN', ← hu', ← hv']
        ring
      have hXY2 : X2 ^ 2 + Y2 ^ 2 = N := by
        have hu' : (r : ℤ) ^ 2 + (s : ℤ) ^ 2 = (u : ℤ) := by exact_mod_cast hrs
        have hv' : (t : ℤ) ^ 2 + (w : ℤ) ^ 2 = (v : ℤ) := by exact_mod_cast htw
        have hN' : (N : ℤ) = (u : ℤ) * (v : ℤ) := by exact_mod_cast huv.symm
        zify [X2, Y2]
        rw [sq_abs, hN', ← hu', ← hv']
        ring
      set A1 := Int.natAbs ((Y1 : ℤ) - (X1 : ℤ))
      set B1 := X1 + Y1
      set A2 := Int.natAbs ((Y2 : ℤ) - (X2 : ℤ))
      set B2 := X2 + Y2
      have hAB1_eq : A1 ^ 2 + B1 ^ 2 = 2 * N := by
        have h1 : (X1 : ℤ) ^ 2 + (Y1 : ℤ) ^ 2 = (N : ℤ) := by exact_mod_cast hXY1
        zify [A1, B1]
        rw [sq_abs]
        linarith
      have hAB2_eq : A2 ^ 2 + B2 ^ 2 = 2 * N := by
        have h2 : (X2 : ℤ) ^ 2 + (Y2 : ℤ) ^ 2 = (N : ℤ) := by exact_mod_cast hXY2
        zify [A2, B2]
        rw [sq_abs]
        linarith
      have hAB1_le : A1 ≤ B1 := by
        have : (A1 : ℤ) ≤ (B1 : ℤ) := by
          dsimp only [A1, B1]
          rw [Int.natCast_natAbs, abs_le]
          omega
        exact_mod_cast this
      have hAB2_le : A2 ≤ B2 := by
        have : (A2 : ℤ) ≤ (B2 : ℤ) := by
          dsimp only [A2, B2]
          rw [Int.natCast_natAbs, abs_le]
          omega
        exact_mod_cast this
      by_cases hA1 : A1 = 5
      · have hA2 : A2 ≠ 5 := by
          intro hA2_eq
          have hB_sq : B1 ^ 2 = B2 ^ 2 := by
            have h1 : 5 ^ 2 + B1 ^ 2 = 2 * N := hA1 ▸ hAB1_eq
            have h2 : 5 ^ 2 + B2 ^ 2 = 2 * N := hA2_eq ▸ hAB2_eq
            omega
          have hB_eq : B1 = B2 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hB_sq
          have hprod_eq : X1 * Y1 = X2 * Y2 := by
            have hS : (X1 + Y1) ^ 2 = (X2 + Y2) ^ 2 := congrArg (· ^ 2) hB_eq
            have hE1 : (X1 + Y1) ^ 2 = X1 ^ 2 + Y1 ^ 2 + 2 * (X1 * Y1) := by ring
            have hE2 : (X2 + Y2) ^ 2 = X2 ^ 2 + Y2 ^ 2 + 2 * (X2 * Y2) := by ring
            omega
          have hX12 : (X1 = X2 ∧ Y1 = Y2) ∨ (X1 = Y2 ∧ Y1 = X2) := by
            have hS : (X1 : ℤ) + Y1 = (X2 : ℤ) + Y2 := by exact_mod_cast hB_eq
            have hP : (X1 : ℤ) * Y1 = (X2 : ℤ) * Y2 := by exact_mod_cast hprod_eq
            have hfac : ((X1 : ℤ) - X2) * ((X1 : ℤ) - Y2) = 0 := by
              have h1 : (X1 : ℤ) ^ 2 - (X2 + Y2 : ℤ) * X1 + (X2 : ℤ) * Y2 =
                  (X1 : ℤ) ^ 2 - (X1 + Y1 : ℤ) * X1 + (X1 : ℤ) * Y1 := by
                rw [hS, hP]
              linear_combination h1
            rcases mul_eq_zero.mp hfac with h1 | h2
            · left
              have hx : X1 = X2 := by omega
              exact ⟨hx, by omega⟩
            · right
              have hx : X1 = Y2 := by omega
              exact ⟨hx, by omega⟩
          rcases hX12 with ⟨hx, _⟩ | ⟨_, hy⟩
          · have hsq : ((X1 : ℤ)) ^ 2 = ((X2 : ℤ)) ^ 2 := by exact_mod_cast congrArg (· ^ 2) hx
            dsimp only [X1, X2] at hsq
            rw [Int.natCast_natAbs, sq_abs] at hsq
            push_cast at hsq
            have hzero : 4 * ((r : ℤ) * s * t * w) = 0 := by
              linear_combination hsq.symm
            have hpos : (0 : ℤ) < 4 * ((r : ℤ) * s * t * w) := by positivity
            linarith
          · have hfac : ((r : ℤ) - s) * ((w : ℤ) - t) = 0 := by
              have hy' : (r : ℤ) * w + (s : ℤ) * t = (r : ℤ) * t + (s : ℤ) * w := by
                exact_mod_cast hy
              linear_combination hy'
            rcases mul_eq_zero.mp hfac with h1 | h2
            · exact hrs_ne (by omega)
            · exact htw_ne (by omega)
        exact rep_from_ne_five hn hAB2_le hA2 hAB2_eq
      · exact rep_from_ne_five hn hAB1_le hA1 hAB1_eq

end OMA.P_oeis_a134002

theorem OMA.solution : type_of% @OMA.S_oeis_a134002.main :=
  OMA.P_oeis_a134002.main_proved
