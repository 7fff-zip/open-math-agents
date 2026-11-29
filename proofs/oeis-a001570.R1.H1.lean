import OMAReductions.R_oeis_a001570_R1

/-!
# Step H1 of oeis-a001570.R1: no even-exponent perfect power `k = a^b > 1` in A001570

For `a > 1` and even `b ≥ 2`, write `x = a^(b / 2) ≥ 2`. From `2 x^2 - 1 = u^2` and
`2 x^2 + 1 = 3 v^2`, the coprime factorization `(2 x - u)(2 x + u) = 3 v^2` yields odd `r, s`
with `4 x = 3 r^2 + s^2` and `(2 u)^2 = (3 r^2 - s^2)^2`. Substituting into
`(4 x)^2 - 2 (2 u)^2 = 8` produces `9 (r^2 - s^2)^2 = 8 (s^2 - 1)(s^2 + 1)`.
Writing `s = 2 s₀ + 1`, `A = s₀ (s₀ + 1)`, `B = 2 A + 1`, and `8 ∣ r^2 - s^2` gives
`A * B = (3 t)^2` with `Nat.Coprime A B`, forcing `A = q^2` and `s^2 = (2 q)^2 + 1`.
Hence `q = 0`, `s = 1`, `r = 1`, and `x = 1`, contradicting `x ≥ 2`.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a001570_R1_H1

open OMA.R_oeis_a001570_R1

lemma sq_of_coprime_mul_eq_sq {m n w : ℕ} (hcop : m.Coprime n) (heq : m * n = w ^ 2) :
    ∃ r : ℕ, m = r ^ 2 := by
  by_cases hm : m = 0
  · exact ⟨0, by simp [hm]⟩
  let f := m.factorization.mapRange (· / 2) (Nat.zero_div 2)
  let r := f.prod (· ^ ·)
  refine ⟨r, Nat.eq_of_factorization_eq hm (by simp [r, f]) ?_⟩
  intro p
  have hs (q : ℕ) (hq : q ∈ f.support) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hq)
  rw [Nat.factorization_pow, show r = f.prod (· ^ ·) from rfl,
    Nat.prod_pow_factorization_eq_self hs]
  have hd : 2 ∣ m.factorization p := by
    by_cases hz : m.factorization p = 0
    · simp [hz]
    · have hf := congrArg (fun t : ℕ => t.factorization p) heq
      rw [Nat.factorization_mul_of_coprime hcop, Finsupp.add_apply, Nat.factorization_pow] at hf
      have hdm : p ∣ m := by
        by_contra hnot
        exact hz (Nat.factorization_eq_zero_of_not_dvd hnot)
      have hdn : ¬ p ∣ n := by
        intro hdn
        have h1 := Nat.dvd_gcd hdm hdn
        rw [hcop.gcd_eq_one] at h1
        have hp1 := Nat.dvd_one.mp h1
        simp [hp1] at hz
      rw [Nat.factorization_eq_zero_of_not_dvd hdn, add_zero] at hf
      exact ⟨w.factorization p, hf⟩
  simp [f, Nat.mul_div_cancel' hd]

lemma odd_sq_sub_one_div_eight (k : ℕ) : ∃ m : ℕ, (2 * k + 1) ^ 2 = 8 * m + 1 := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨2 * j ^ 2 + j, by ring⟩
  · exact ⟨2 * j ^ 2 + 3 * j + 1, by ring⟩

theorem H1_proof : OMA.R_oeis_a001570_R1.H1 := by
  intro a b u v ha hb heven hu hv
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  set x : ℕ := a ^ k
  have hx2 : 2 ≤ x := by
    have h1 : 2 ≤ a ^ 1 := by simp; omega
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) hk)
  have hpow : a ^ (k + k) = x ^ 2 := by rw [pow_add, sq]
  rw [hpow] at hu hv
  have hu2 : 2 * x ^ 2 = u ^ 2 + 1 := by
    have : 1 ≤ 2 * x ^ 2 := by nlinarith
    omega
  have hu_lt : u < 2 * x := by nlinarith
  have hu_odd : u % 2 = 1 := by
    have hmod := congrArg (· % 2) hu2
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · exfalso
      have : u ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
      omega
    · exact h1
  have hfac : (2 * x - u) * (2 * x + u) = 3 * v ^ 2 := by
    zify [le_of_lt hu_lt]
    have hu2Z : 2 * (x : ℤ) ^ 2 = (u : ℤ) ^ 2 + 1 := by exact_mod_cast hu2
    have hvZ : 2 * (x : ℤ) ^ 2 + 1 = 3 * (v : ℤ) ^ 2 := by exact_mod_cast hv
    nlinarith
  have hcop : (2 * x - u).Coprime (2 * x + u) := by
    apply Nat.coprime_of_dvd
    intro p hp hd1 hd2
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have h4x : p ∣ 4 * x := by
      have := Nat.dvd_add hd2 hd1
      rwa [show 2 * x + u + (2 * x - u) = 4 * x by omega] at this
    have h2u : p ∣ 2 * u := by
      have := Nat.dvd_sub hd2 hd1
      rwa [show 2 * x + u - (2 * x - u) = 2 * u by omega] at this
    have hpx : p ∣ x := by
      rcases hp.dvd_mul.mp h4x with h4 | hx
      · have h2 : p ∣ 2 * 2 := h4
        rcases hp.dvd_mul.mp h2 with h | h <;>
          exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
      · exact hx
    have hpu : p ∣ u := by
      rcases hp.dvd_mul.mp h2u with h2 | hpu'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
      · exact hpu'
    have hp1 : p ∣ 1 := by
      have h1 : p ∣ 2 * x ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpx (by norm_num)) 2
      have h2 : p ∣ u ^ 2 := dvd_pow hpu (by norm_num)
      have := Nat.dvd_sub h1 h2
      rwa [show 2 * x ^ 2 - u ^ 2 = 1 by omega] at this
    exact hp.not_dvd_one hp1
  -- Split on which factor is divisible by `3`
  have hrs : ∃ r s : ℕ, 4 * x = 3 * r ^ 2 + s ^ 2 ∧
      (2 * (u : ℤ)) ^ 2 = (3 * (r : ℤ) ^ 2 - (s : ℤ) ^ 2) ^ 2 ∧
      r % 2 = 1 ∧ s % 2 = 1 := by
    have h3d : 3 ∣ (2 * x - u) * (2 * x + u) := hfac ▸ dvd_mul_right 3 _
    rcases Nat.prime_three.dvd_mul.mp h3d with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hmul : c * (2 * x + u) = v ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        rw [← mul_assoc, ← hc, hfac]
      have hcop' : c.Coprime (2 * x + u) :=
        hcop.coprime_dvd_left ⟨3, hc.trans (mul_comm _ _)⟩
      obtain ⟨r, hr⟩ := sq_of_coprime_mul_eq_sq hcop' hmul
      obtain ⟨s, hs⟩ := sq_of_coprime_mul_eq_sq hcop'.symm (by rw [mul_comm]; exact hmul)
      refine ⟨r, s, ?_, ?_, ?_, ?_⟩
      · rw [hr] at hc; omega
      · rw [hr] at hc
        have h1 : 2 * (x : ℤ) - (u : ℤ) = 3 * (r : ℤ) ^ 2 := by
          have : 2 * x - u = 3 * r ^ 2 := hc
          zify [le_of_lt hu_lt] at this
          exact this
        have h2 : 2 * (x : ℤ) + (u : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hs
        have h3 : 2 * (u : ℤ) = (s : ℤ) ^ 2 - 3 * (r : ℤ) ^ 2 := by linarith
        rw [h3]; ring
      · rw [hr] at hc
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · exfalso
          have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
          omega
        · exact h1
      · rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
        · exfalso
          have : s ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
          omega
        · exact h1
    · have hmul : (2 * x - u) * c = v ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        calc 3 * ((2 * x - u) * c) = (2 * x - u) * (3 * c) := by ring
          _ = 3 * v ^ 2 := by rw [← hc, hfac]
      have hcop' : (2 * x - u).Coprime c :=
        hcop.coprime_dvd_right ⟨3, hc.trans (mul_comm _ _)⟩
      obtain ⟨s, hs⟩ := sq_of_coprime_mul_eq_sq hcop' hmul
      obtain ⟨r, hr⟩ := sq_of_coprime_mul_eq_sq hcop'.symm (by rw [mul_comm]; exact hmul)
      refine ⟨r, s, ?_, ?_, ?_, ?_⟩
      · rw [hr] at hc; omega
      · rw [hr] at hc
        have h1 : 2 * (x : ℤ) - (u : ℤ) = (s : ℤ) ^ 2 := by
          zify [le_of_lt hu_lt] at hs
          exact hs
        have h2 : 2 * (x : ℤ) + (u : ℤ) = 3 * (r : ℤ) ^ 2 := by exact_mod_cast hc
        have h3 : 2 * (u : ℤ) = 3 * (r : ℤ) ^ 2 - (s : ℤ) ^ 2 := by linarith
        rw [h3]
      · rw [hr] at hc
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · exfalso
          have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
          omega
        · exact h1
      · rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
        · exfalso
          have : s ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
          omega
        · exact h1
  obtain ⟨r, s, h4x, h2u, hr_odd, hs_odd⟩ := hrs
  -- Main quartic identity: `9 * (r^2 - s^2)^2 = 8 * (s^2 - 1) * (s^2 + 1)`
  have hquartic : 9 * ((r : ℤ) ^ 2 - (s : ℤ) ^ 2) ^ 2 =
      8 * ((s : ℤ) ^ 2 - 1) * ((s : ℤ) ^ 2 + 1) := by
    have h4xZ : 4 * (x : ℤ) = 3 * (r : ℤ) ^ 2 + (s : ℤ) ^ 2 := by exact_mod_cast h4x
    have hu2Z : 2 * (x : ℤ) ^ 2 = (u : ℤ) ^ 2 + 1 := by exact_mod_cast hu2
    have h8 : (4 * (x : ℤ)) ^ 2 - 2 * (2 * (u : ℤ)) ^ 2 = 8 := by linarith
    rw [h4xZ, h2u] at h8
    linarith
  -- Write `r = 2 r₀ + 1`, `s = 2 s₀ + 1`, and factor out `64`
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r = 2 * r₀ + 1 := ⟨r / 2, by omega⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s = 2 * s₀ + 1 := ⟨s / 2, by omega⟩
  obtain ⟨mr, hmr⟩ := odd_sq_sub_one_div_eight r₀
  obtain ⟨ms, hms⟩ := odd_sq_sub_one_div_eight s₀
  let t : ℤ := (mr : ℤ) - (ms : ℤ)
  have hdiff8 : (r : ℤ) ^ 2 - (s : ℤ) ^ 2 = 8 * t := by
    have h1 : (r : ℤ) ^ 2 = 8 * (mr : ℤ) + 1 := by rw [hr₀]; exact_mod_cast hmr
    have h2 : (s : ℤ) ^ 2 = 8 * (ms : ℤ) + 1 := by rw [hs₀]; exact_mod_cast hms
    dsimp only [t]; linarith
  let A : ℕ := s₀ * (s₀ + 1)
  let B : ℕ := 2 * A + 1
  have hs_sub : (s : ℤ) ^ 2 - 1 = 4 * (A : ℤ) := by
    rw [hs₀]; dsimp only [A]; push_cast; ring
  have hs_add : (s : ℤ) ^ 2 + 1 = 2 * (B : ℤ) := by
    rw [hs₀]; dsimp only [B, A]; push_cast; ring
  rw [hdiff8, hs_sub, hs_add] at hquartic
  have hAB_Z : (A : ℤ) * (B : ℤ) = (3 * t) ^ 2 := by linarith
  have hAB : A * B = (3 * t.natAbs) ^ 2 := by
    have h1 : ((A * B : ℕ) : ℤ) = (((3 * t.natAbs) ^ 2 : ℕ) : ℤ) := by
      push_cast
      have hsq : |t| ^ 2 = t ^ 2 := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h]; ring
      rw [hAB_Z, mul_pow, mul_pow, hsq]
    exact_mod_cast h1
  have hcopAB : A.Coprime B := by
    apply Nat.coprime_of_dvd
    intro p hp hdA hdB
    have h1 : p ∣ 1 := by
      have h2A : p ∣ 2 * A := dvd_mul_of_dvd_right hdA 2
      have := Nat.dvd_sub hdB h2A
      rwa [show B - 2 * A = 1 by dsimp only [B]; omega] at this
    exact hp.not_dvd_one h1
  obtain ⟨q, hq⟩ := sq_of_coprime_mul_eq_sq hcopAB hAB
  -- Now `s^2 = 4 * A + 1 = (2 * q)^2 + 1`, forcing `q = 0`, `s = 1`, `r = 1`, `x = 1`!
  have hs_sq : s ^ 2 = (2 * q) ^ 2 + 1 := by
    rw [hs₀, show (2 * s₀ + 1) ^ 2 = 4 * A + 1 by dsimp only [A]; ring, hq]
    ring
  have hq0 : q = 0 := by
    by_contra hqne
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hqne
    have hlt1 : 2 * q < s := by nlinarith only [hs_sq, hq1]
    have hlt2 : s < 2 * q + 1 := by nlinarith only [hs_sq, hq1]
    omega
  rw [hq0] at hs_sq
  have hs1 : s = 1 := by nlinarith only [hs_sq]
  have hA0 : A = 0 := by rw [hq, hq0]; simp
  rw [hA0, Nat.cast_zero, zero_mul] at hAB_Z
  have ht0 : t = 0 := by nlinarith only [hAB_Z]
  rw [ht0, mul_zero] at hdiff8
  have hr1 : r = 1 := by
    have h1 : (r : ℤ) ^ 2 = 1 := by rw [hs1] at hdiff8; push_cast at hdiff8; linarith only [hdiff8]
    have h2 : r ^ 2 = 1 := by exact_mod_cast h1
    nlinarith only [h2]
  rw [hr1, hs1] at h4x
  omega

end OMA.P_oeis_a001570_R1_H1

theorem OMA.solution : OMA.R_oeis_a001570_R1.H1 :=
  OMA.P_oeis_a001570_R1_H1.H1_proof
