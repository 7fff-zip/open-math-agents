import OMAReductions.R_OeisA38771_conjecture2_R1_H1_R1

/-!
# OeisA38771.conjecture2.R1.H1.R1.H3

For each `106 ≤ n ≤ 120` an explicit composite `c = d * e` (both factors primes `≥ p_n`, so `c < p_n ^ 3`)
makes `p_0 ⋯ p_(n-1) + c` prime (237 to 277 digits). Each such prime, and every large prime used along
the way, is proved prime by Pocklington's criterion or the Brillhart–Lehmer–Selfridge cube-root test (both proved below) with the modular powers evaluated by
the kernel; primes below `10 ^ 6` are proved by `norm_num`. `Nat.nth Nat.Prime j` for `j ≤ 120` is read
off a table of prime counts that the kernel checks against trial division. The certificates were found
with yafu (AVX-512 ECM) and are checked here from scratch. Same method as the H1 proof (#44922).
-/

namespace PfA38771H3

/-- The first 121 primes. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661]

/-- `CT.getD m 0` is the number of primes below `m`, for `m ≤ 661`. -/
def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120, 120]

end PfA38771H3

namespace PfA38771H3

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's and the Brillhart–Lehmer–Selfridge criteria

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Under Pocklington's hypotheses every prime factor `p` of `N` satisfies `p ≡ 1 (mod F)`. -/
theorem pock_dvd (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : fprod fs ∣ p - 1 := by
  set F := fprod fs with hFdef
  have := Fact.mk hp
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  exact hord ▸ orderOf_dvd_of_pow_eq_one hfer

theorem le_of_pock_dvd {F p : ℕ} (hp : p.Prime) (h : F ∣ p - 1) : F + 1 ≤ p := by
  have h2 := hp.two_le
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq2 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hFle := le_of_pock_dvd hp
    (pock_dvd N R a fs hfs h1 hFR ha hg _ hp (Nat.minFac_dvd N))
  have : (fprod fs + 1) ^ 2 ≤ N.minFac ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

/-- Brillhart–Lehmer–Selfridge: the same hypotheses with only `N < F ^ 3`, plus: writing
`R = c₂ F + c₁` with `0 < c₁ < F`, `c₁ ^ 2 - 4 c₂` is not a perfect square. -/
theorem bls (N R a s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hcube : N < fprod fs ^ 3)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (hc1 : 0 < R % fprod fs)
    (hd : (R % fprod fs) ^ 2 < 4 * (R / fprod fs) ∨
      (s ^ 2 < (R % fprod fs) ^ 2 - 4 * (R / fprod fs) ∧
        (R % fprod fs) ^ 2 - 4 * (R / fprod fs) < (s + 1) ^ 2)) : N.Prime := by
  have hD := pock_dvd N R a fs hfs h1 hFR ha hg
  set F := fprod fs with hFdef
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : N.minFac ∣ N := Nat.minFac_dvd N
  generalize N.minFac = p at hp hpd
  obtain ⟨y, hy⟩ := hpd
  have hy1 : y ≠ 1 := fun h => hN (by rw [hy, h, mul_one]; exact hp)
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; omega
  have hq : y.minFac.Prime := Nat.minFac_prime hy1
  have hqd : y.minFac ∣ y := Nat.minFac_dvd y
  generalize y.minFac = q at hq hqd
  obtain ⟨z, hz⟩ := hqd
  have hqN : q ∣ N := ⟨p * z, by rw [hy, hz]; ring⟩
  have hp1 := hD p hp ⟨y, hy⟩
  have hq1 := hD q hq hqN
  have hpF := le_of_pock_dvd hp hp1
  have hqF := le_of_pock_dvd hq hq1
  have hz1 : z = 1 := by
    by_contra hz1
    have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; exact hy0 hz
    have hr : z.minFac.Prime := Nat.minFac_prime hz1
    have hrz : z.minFac ≤ z := Nat.minFac_le (by omega)
    have hrd : z.minFac ∣ z := Nat.minFac_dvd z
    generalize z.minFac = r at hr hrz hrd
    obtain ⟨t, ht⟩ := hrd
    have hrN : r ∣ N := ⟨p * q * t, by rw [hy, hz, ht]; ring⟩
    have hrF := le_of_pock_dvd hr (hD r hr hrN)
    have h3 : (F + 1) ^ 3 ≤ N := by
      rw [hy, hz]
      calc (F + 1) ^ 3 = (F + 1) * ((F + 1) * (F + 1)) := by ring
        _ ≤ p * (q * z) := Nat.mul_le_mul hpF (Nat.mul_le_mul hqF (le_trans hrF hrz))
    have : F ^ 3 < (F + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  rw [hz1, mul_one] at hz
  obtain ⟨u, hu⟩ := hp1
  obtain ⟨v, hv⟩ := hq1
  have hpe : p = F * u + 1 := by have := hp.two_le; omega
  have hqe : q = F * v + 1 := by have := hq.two_le; omega
  have hNe : N = (F * u + 1) * (F * v + 1) := by rw [hy, hz, hpe, hqe]
  have hR : R = F * (u * v) + (u + v) := by
    have h2 : F * R = F * (F * (u * v) + (u + v)) := by
      rw [← hFR, hNe]
      have : (F * u + 1) * (F * v + 1) = F * (F * (u * v) + (u + v)) + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left hF h2
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hpe; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hqe; omega
    · exact h
  have huv : u * v < F := by
    by_contra hc
    have : F ^ 3 ≤ N := by
      rw [hNe]
      calc F ^ 3 = F * F * F := by ring
        _ ≤ F * F * (u * v) := Nat.mul_le_mul_left _ (by omega)
        _ = (F * u) * (F * v) := by ring
        _ ≤ (F * u + 1) * (F * v + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hsum : u + v < F := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have e : (u' + 1) * (v' + 1) + 1 = u' * v' + (u' + 1 + (v' + 1)) := by ring
    have h2 : u' + 1 + (v' + 1) ≤ (u' + 1) * (v' + 1) + 1 := by
      rw [e]; exact Nat.le_add_left _ _
    rcases Nat.lt_or_ge (u' + 1 + (v' + 1)) F with h | h
    · exact h
    · have hEq : u' + 1 + (v' + 1) = F := by omega
      have : R % F = 0 := by rw [hR, hEq]; simp
      omega
  have hc1' : R % F = u + v := by
    rw [hR, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsum
  have hc2' : R / F = u * v := by
    rw [hR, Nat.mul_add_div hF, Nat.div_eq_of_lt hsum, add_zero]
  rw [hc1', hc2'] at hd
  -- (u + v) ^ 2 - 4 u v is the square of the gap between u and v
  obtain ⟨m, M, w, hmM, hsq⟩ : ∃ m M w : ℕ, M = m + w ∧
      (u + v) ^ 2 = 4 * (u * v) + w ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨u, u + w, w, rfl, by ring⟩
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨v, v + w, w, rfl, by ring⟩
  have hsub : (u + v) ^ 2 - 4 * (u * v) = w ^ 2 := by
    rw [hsq]; exact Nat.add_sub_cancel_left _ _
  rcases hd with hd | ⟨h1, h2⟩
  · rw [hsq] at hd; omega
  · rw [hsub] at h1 h2
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h1
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h2
    omega

-- The kernel-checkable forms

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

/-- The Brillhart–Lehmer–Selfridge test as one Boolean (`s` is an integer square root witness). -/
noncomputable def blsB (N R a k s : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N (fprod fs ^ 3) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1) &&
    Nat.blt 0 (R % fprod fs) &&
    (Nat.blt ((R % fprod fs) ^ 2) (4 * (R / fprod fs)) ||
      (Nat.blt (s ^ 2) ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) &&
        Nat.blt ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) ((s + 1) ^ 2)))

theorem bls_of (N R a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N R a k s fs = true) : N.Prime := by
  simp only [blsB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hFR⟩, hcube⟩, hk⟩, ha⟩, hg⟩, hc1⟩, hd⟩ := h
  refine bls N R a s fs hfs h1 hFR hcube ?_ ?_ hc1 hd
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771H3

namespace PfA38771H3

open Finset

-- Small primes by trial division (used only below 661)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 661 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 662 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 661) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 121).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 661)

set_option maxHeartbeats 0 in
theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 121) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 120) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 121) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 121 by rfl]; exact hn), one_mul, Qf]

end PfA38771H3

namespace PfA38771H3

-- Witnesses: c = Wc[n], with the factor Wd[n] (entries below 106 are unused fillers)

def Wc : List ℕ := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 188887007, 142705061, 182288243, 177234749, 57079837, 178307839, 94707071, 229593737, 233737957, 261810361, 143856649, 198282857, 268435163, 236626223, 16056013]

def Wd : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3581, 6967, 8123, 6701, 4793, 12281, 3643, 14419, 9439, 16061, 4397, 2447, 12941, 7759, 4001]

noncomputable def wB : Bool :=
  (List.range 121).all (fun n =>
    Nat.blt 1 (Wc.getD n 0) && Nat.ble 2 (Wd.getD n 0) && Nat.blt (Wd.getD n 0) (Wc.getD n 0) &&
      Nat.beq (Wc.getD n 0 % Wd.getD n 0) 0 && Nat.blt (Wc.getD n 0) (P.getD n 0 ^ 3))

set_option maxHeartbeats 0 in
theorem wB_ok : wB = true := by decide +kernel

-- Primality certificates

theorem s0 : Nat.Prime 691799 := by norm_num

set_option maxHeartbeats 0 in
theorem c1 : Nat.Prime 379631274724099 :=
  bls_of 379631274724099 ((379631274724099 - 1) / fprod [(691799, 1)]) 2 49 162894 [(691799, 1)] ⟨s0, trivial⟩ (by decide +kernel)

theorem s2 : Nat.Prime 2 := by norm_num

theorem s3 : Nat.Prime 3 := by norm_num

theorem s4 : Nat.Prime 7 := by norm_num

theorem s5 : Nat.Prime 1229 := by norm_num

set_option maxHeartbeats 0 in
theorem c6 : Nat.Prime 199046966862130985559132618844359522063431164997719 :=
  bls_of 199046966862130985559132618844359522063431164997719 ((199046966862130985559132618844359522063431164997719 - 1) / fprod [(379631274724099, 1), (2, 1), (3, 2), (7, 1), (1229, 1)]) 11 168 48598663551988205682 [(379631274724099, 1), (2, 1), (3, 2), (7, 1), (1229, 1)] ⟨c1, s2, s3, s4, s5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c7 : Nat.Prime 40699866799878744907354024313300590223467882784343157241685150338563455467791 :=
  pock_of 40699866799878744907354024313300590223467882784343157241685150338563455467791 ((40699866799878744907354024313300590223467882784343157241685150338563455467791 - 1) / fprod [(199046966862130985559132618844359522063431164997719, 1)]) 2 255 [(199046966862130985559132618844359522063431164997719, 1)] ⟨c6, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c8 : Nat.Prime 28122329575900028539604090810587027072877387877782865435435477553375213450107337684691 :=
  pock_of 28122329575900028539604090810587027072877387877782865435435477553375213450107337684691 ((28122329575900028539604090810587027072877387877782865435435477553375213450107337684691 - 1) / fprod [(40699866799878744907354024313300590223467882784343157241685150338563455467791, 1)]) 2 284 [(40699866799878744907354024313300590223467882784343157241685150338563455467791, 1)] ⟨c7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c9 : Nat.Prime 13072086505376861204066430158782025958700210398599307152506496030154535429408112161853647269496185819110420032507589255501481616925409634563873601 :=
  pock_of 13072086505376861204066430158782025958700210398599307152506496030154535429408112161853647269496185819110420032507589255501481616925409634563873601 ((13072086505376861204066430158782025958700210398599307152506496030154535429408112161853647269496185819110420032507589255501481616925409634563873601 - 1) / fprod [(28122329575900028539604090810587027072877387877782865435435477553375213450107337684691, 1)]) 2 483 [(28122329575900028539604090810587027072877387877782865435435477553375213450107337684691, 1)] ⟨c8, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c10 : Nat.Prime 35982431289268410185586604641713693158641793079027278146450065613335959343239333320143468122884074802525020465174857139134374344294900562641011775898959222192194696065752601550468104170628888092105243 :=
  pock_of 35982431289268410185586604641713693158641793079027278146450065613335959343239333320143468122884074802525020465174857139134374344294900562641011775898959222192194696065752601550468104170628888092105243 ((35982431289268410185586604641713693158641793079027278146450065613335959343239333320143468122884074802525020465174857139134374344294900562641011775898959222192194696065752601550468104170628888092105243 - 1) / fprod [(13072086505376861204066430158782025958700210398599307152506496030154535429408112161853647269496185819110420032507589255501481616925409634563873601, 1)]) 2 663 [(13072086505376861204066430158782025958700210398599307152506496030154535429408112161853647269496185819110420032507589255501481616925409634563873601, 1)] ⟨c9, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c11 : Nat.Prime 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549175072397 :=
  pock_of 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549175072397 ((151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549175072397 - 1) / fprod [(35982431289268410185586604641713693158641793079027278146450065613335959343239333320143468122884074802525020465174857139134374344294900562641011775898959222192194696065752601550468104170628888092105243, 1)]) 2 785 [(35982431289268410185586604641713693158641793079027278146450065613335959343239333320143468122884074802525020465174857139134374344294900562641011775898959222192194696065752601550468104170628888092105243, 1)] ⟨c10, trivial⟩ (by decide +kernel)

theorem s12 : Nat.Prime 4969 := by norm_num

set_option maxHeartbeats 0 in
theorem c13 : Nat.Prime 4505730193 :=
  bls_of 4505730193 ((4505730193 - 1) / fprod [(4969, 1)]) 2 33 2409 [(4969, 1)] ⟨s12, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c14 : Nat.Prime 10082521393755022377111037607 :=
  bls_of 10082521393755022377111037607 ((10082521393755022377111037607 - 1) / fprod [(4505730193, 1)]) 2 94 420933264 [(4505730193, 1)] ⟨c13, trivial⟩ (by decide +kernel)

theorem s15 : Nat.Prime 5 := by norm_num

theorem s16 : Nat.Prime 65407 := by norm_num

theorem s17 : Nat.Prime 227251 := by norm_num

theorem s18 : Nat.Prime 44839 := by norm_num

set_option maxHeartbeats 0 in
theorem c19 : Nat.Prime 37395727 :=
  pock_of 37395727 ((37395727 - 1) / fprod [(44839, 1)]) 2 26 [(44839, 1)] ⟨s18, trivial⟩ (by decide +kernel)

theorem s20 : Nat.Prime 447701 := by norm_num

set_option maxHeartbeats 0 in
theorem c21 : Nat.Prime 832723861 :=
  pock_of 832723861 ((832723861 - 1) / fprod [(447701, 1)]) 2 30 [(447701, 1)] ⟨s20, trivial⟩ (by decide +kernel)

theorem s22 : Nat.Prime 653 := by norm_num

set_option maxHeartbeats 0 in
theorem c23 : Nat.Prime 8930429 :=
  bls_of 8930429 ((8930429 - 1) / fprod [(653, 1)]) 2 24 615 [(653, 1)] ⟨s22, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c24 : Nat.Prime 71443433 :=
  pock_of 71443433 ((71443433 - 1) / fprod [(8930429, 1)]) 2 27 [(8930429, 1)] ⟨c23, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c25 : Nat.Prime 25839198036881027 :=
  bls_of 25839198036881027 ((25839198036881027 - 1) / fprod [(71443433, 1)]) 2 55 4456356 [(71443433, 1)] ⟨c24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c26 : Nat.Prime 31955039878290776127933541357312737580428079620529232349487119179045983346182751267299241142546674929736622871200154062003574998346112247850412884785470954189075726337502262024116236085686466778076528063240502021 :=
  bls_of 31955039878290776127933541357312737580428079620529232349487119179045983346182751267299241142546674929736622871200154062003574998346112247850412884785470954189075726337502262024116236085686466778076528063240502021 ((31955039878290776127933541357312737580428079620529232349487119179045983346182751267299241142546674929736622871200154062003574998346112247850412884785470954189075726337502262024116236085686466778076528063240502021 - 1) / fprod [(10082521393755022377111037607, 1), (2, 2), (3, 1), (5, 1), (65407, 1), (227251, 1), (37395727, 1), (832723861, 1), (25839198036881027, 1)]) 6 703 264177910151377555228173368798959881028522507969612360516496725457312376 [(10082521393755022377111037607, 1), (2, 2), (3, 1), (5, 1), (65407, 1), (227251, 1), (37395727, 1), (832723861, 1), (25839198036881027, 1)] ⟨c14, s2, s3, s15, s16, s17, c19, c21, c25, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c27 : Nat.Prime 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724255033528991 :=
  pock_of 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724255033528991 ((88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724255033528991 - 1) / fprod [(31955039878290776127933541357312737580428079620529232349487119179045983346182751267299241142546674929736622871200154062003574998346112247850412884785470954189075726337502262024116236085686466778076528063240502021, 1)]) 2 794 [(31955039878290776127933541357312737580428079620529232349487119179045983346182751267299241142546674929736622871200154062003574998346112247850412884785470954189075726337502262024116236085686466778076528063240502021, 1)] ⟨c26, trivial⟩ (by decide +kernel)

theorem s28 : Nat.Prime 2269 := by norm_num

set_option maxHeartbeats 0 in
theorem c29 : Nat.Prime 6965831 :=
  bls_of 6965831 ((6965831 - 1) / fprod [(2269, 1)]) 2 23 800 [(2269, 1)] ⟨s28, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c30 : Nat.Prime 57386953818851 :=
  bls_of 57386953818851 ((57386953818851 - 1) / fprod [(6965831, 1)]) 2 46 1272518 [(6965831, 1)] ⟨c29, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c31 : Nat.Prime 59682431971605041 :=
  pock_of 59682431971605041 ((59682431971605041 - 1) / fprod [(57386953818851, 1)]) 2 56 [(57386953818851, 1)] ⟨c30, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c32 : Nat.Prime 12147434427584101990254829 :=
  pock_of 12147434427584101990254829 ((12147434427584101990254829 - 1) / fprod [(59682431971605041, 1)]) 2 84 [(59682431971605041, 1)] ⟨c31, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c33 : Nat.Prime 48589737710336407961019317 :=
  pock_of 48589737710336407961019317 ((48589737710336407961019317 - 1) / fprod [(12147434427584101990254829, 1)]) 2 86 [(12147434427584101990254829, 1)] ⟨c32, trivial⟩ (by decide +kernel)

theorem s34 : Nat.Prime 37 := by norm_num

theorem s35 : Nat.Prime 3517 := by norm_num

theorem s36 : Nat.Prime 115183 := by norm_num

theorem s37 : Nat.Prime 511519 := by norm_num

set_option maxHeartbeats 0 in
theorem c38 : Nat.Prime 787739261 :=
  pock_of 787739261 ((787739261 - 1) / fprod [(511519, 1)]) 2 30 [(511519, 1)] ⟨s37, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c39 : Nat.Prime 180590993879583916824584218203927452089071214066343244969677344198682658073329944621242916425539903249807591667343629257565112122927073 :=
  bls_of 180590993879583916824584218203927452089071214066343244969677344198682658073329944621242916425539903249807591667343629257565112122927073 ((180590993879583916824584218203927452089071214066343244969677344198682658073329944621242916425539903249807591667343629257565112122927073 - 1) / fprod [(48589737710336407961019317, 1), (2, 5), (7, 1), (37, 1), (3517, 1), (115183, 1), (787739261, 1)]) 3 446 13472568895531558820007630654283216209922850358 [(48589737710336407961019317, 1), (2, 5), (7, 1), (37, 1), (3517, 1), (115183, 1), (787739261, 1)] ⟨c33, s2, s4, s34, s35, s36, c38, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c40 : Nat.Prime 126035032481930491942947040481119691593090873725504553309390655640008138751925361419483462479132357136764347670286153500900791688309040735987446843081969038381471914732398659769464286297494077061176339364446298221 :=
  pock_of 126035032481930491942947040481119691593090873725504553309390655640008138751925361419483462479132357136764347670286153500900791688309040735987446843081969038381471914732398659769464286297494077061176339364446298221 ((126035032481930491942947040481119691593090873725504553309390655640008138751925361419483462479132357136764347670286153500900791688309040735987446843081969038381471914732398659769464286297494077061176339364446298221 - 1) / fprod [(180590993879583916824584218203927452089071214066343244969677344198682658073329944621242916425539903249807591667343629257565112122927073, 1)]) 2 705 [(180590993879583916824584218203927452089071214066343244969677344198682658073329944621242916425539903249807591667343629257565112122927073, 1)] ⟨c39, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c41 : Nat.Prime 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150440878733 :=
  pock_of 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150440878733 ((52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150440878733 - 1) / fprod [(126035032481930491942947040481119691593090873725504553309390655640008138751925361419483462479132357136764347670286153500900791688309040735987446843081969038381471914732398659769464286297494077061176339364446298221, 1)]) 2 803 [(126035032481930491942947040481119691593090873725504553309390655640008138751925361419483462479132357136764347670286153500900791688309040735987446843081969038381471914732398659769464286297494077061176339364446298221, 1)] ⟨c40, trivial⟩ (by decide +kernel)

theorem s42 : Nat.Prime 242261 := by norm_num

theorem s43 : Nat.Prime 11 := by norm_num

theorem s44 : Nat.Prime 13 := by norm_num

set_option maxHeartbeats 0 in
theorem c45 : Nat.Prime 1321582853225606533850861 :=
  bls_of 1321582853225606533850861 ((1321582853225606533850861 - 1) / fprod [(242261, 1), (2, 2), (5, 1), (11, 1), (13, 1)]) 2 81 656080340 [(242261, 1), (2, 2), (5, 1), (11, 1), (13, 1)] ⟨s42, s2, s15, s43, s44, trivial⟩ (by decide +kernel)

theorem s46 : Nat.Prime 1993 := by norm_num

theorem s47 : Nat.Prime 2099 := by norm_num

theorem s48 : Nat.Prime 61949 := by norm_num

theorem s49 : Nat.Prime 376949 := by norm_num

theorem s50 : Nat.Prime 10861 := by norm_num

set_option maxHeartbeats 0 in
theorem c51 : Nat.Prime 9753179 :=
  pock_of 9753179 ((9753179 - 1) / fprod [(10861, 1)]) 2 24 [(10861, 1)] ⟨s50, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c52 : Nat.Prime 19506359 :=
  pock_of 19506359 ((19506359 - 1) / fprod [(9753179, 1)]) 2 25 [(9753179, 1)] ⟨c51, trivial⟩ (by decide +kernel)

theorem s53 : Nat.Prime 149119 := by norm_num

set_option maxHeartbeats 0 in
theorem c54 : Nat.Prime 3126130717 :=
  pock_of 3126130717 ((3126130717 - 1) / fprod [(149119, 1)]) 2 32 [(149119, 1)] ⟨s53, trivial⟩ (by decide +kernel)

theorem s55 : Nat.Prime 51431 := by norm_num

set_option maxHeartbeats 0 in
theorem c56 : Nat.Prime 12740542351171 :=
  bls_of 12740542351171 ((12740542351171 - 1) / fprod [(51431, 1)]) 2 44 29373 [(51431, 1)] ⟨s55, trivial⟩ (by decide +kernel)

theorem s57 : Nat.Prime 109 := by norm_num

set_option maxHeartbeats 0 in
theorem c58 : Nat.Prime 1585764701 :=
  bls_of 1585764701 ((1585764701 - 1) / fprod [(109, 1), (2, 2), (5, 2)]) 3 31 3782 [(109, 1), (2, 2), (5, 2)] ⟨s57, s2, s15, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c59 : Nat.Prime 375859028918139499937 :=
  bls_of 375859028918139499937 ((375859028918139499937 - 1) / fprod [(1585764701, 1)]) 2 69 741740286 [(1585764701, 1)] ⟨c58, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c60 : Nat.Prime 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407005072938259 :=
  bls_of 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407005072938259 ((31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407005072938259 - 1) / fprod [(1321582853225606533850861, 1), (2, 1), (1993, 1), (2099, 1), (61949, 1), (376949, 1), (19506359, 1), (3126130717, 1), (12740542351171, 1), (375859028918139499937, 1)]) 2 813 42069888306091017755151728919332418887789543817659996232044390660714416840610000128462926852 [(1321582853225606533850861, 1), (2, 1), (1993, 1), (2099, 1), (61949, 1), (376949, 1), (19506359, 1), (3126130717, 1), (12740542351171, 1), (375859028918139499937, 1)] ⟨c45, s2, s46, s47, s48, s49, c52, c54, c56, c59, trivial⟩ (by decide +kernel)

theorem s61 : Nat.Prime 56531 := by norm_num

set_option maxHeartbeats 0 in
theorem c62 : Nat.Prime 24994390217 :=
  bls_of 24994390217 ((24994390217 - 1) / fprod [(56531, 1)]) 2 35 46418 [(56531, 1)] ⟨s61, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c63 : Nat.Prime 2267372681809838168831 :=
  bls_of 2267372681809838168831 ((2267372681809838168831 - 1) / fprod [(24994390217, 1)]) 2 71 15732092338 [(24994390217, 1)] ⟨c62, trivial⟩ (by decide +kernel)

theorem s64 : Nat.Prime 23 := by norm_num

theorem s65 : Nat.Prime 62773 := by norm_num

set_option maxHeartbeats 0 in
theorem c66 : Nat.Prime 2134283 :=
  pock_of 2134283 ((2134283 - 1) / fprod [(62773, 1)]) 2 22 [(62773, 1)] ⟨s65, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c67 : Nat.Prime 12805699 :=
  pock_of 12805699 ((12805699 - 1) / fprod [(2134283, 1)]) 2 24 [(2134283, 1)] ⟨c66, trivial⟩ (by decide +kernel)

theorem s68 : Nat.Prime 73 := by norm_num

set_option maxHeartbeats 0 in
theorem c69 : Nat.Prime 21191171 :=
  bls_of 21191171 ((21191171 - 1) / fprod [(73, 1), (2, 1), (5, 1)]) 2 25 558 [(73, 1), (2, 1), (5, 1)] ⟨s68, s2, s15, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c70 : Nat.Prime 550970447 :=
  pock_of 550970447 ((550970447 - 1) / fprod [(21191171, 1)]) 2 30 [(21191171, 1)] ⟨c69, trivial⟩ (by decide +kernel)

theorem s71 : Nat.Prime 326903 := by norm_num

set_option maxHeartbeats 0 in
theorem c72 : Nat.Prime 26670054353 :=
  pock_of 26670054353 ((26670054353 - 1) / fprod [(326903, 1)]) 2 35 [(326903, 1)] ⟨s71, trivial⟩ (by decide +kernel)

theorem s73 : Nat.Prime 400579 := by norm_num

set_option maxHeartbeats 0 in
theorem c74 : Nat.Prime 137693612217289 :=
  bls_of 137693612217289 ((137693612217289 - 1) / fprod [(400579, 1)]) 2 47 39689 [(400579, 1)] ⟨s73, trivial⟩ (by decide +kernel)

theorem s75 : Nat.Prime 530797 := by norm_num

set_option maxHeartbeats 0 in
theorem c76 : Nat.Prime 121021717 :=
  pock_of 121021717 ((121021717 - 1) / fprod [(530797, 1)]) 2 27 [(530797, 1)] ⟨s75, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c77 : Nat.Prime 898785692514617 :=
  pock_of 898785692514617 ((898785692514617 - 1) / fprod [(121021717, 1)]) 2 50 [(121021717, 1)] ⟨c76, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c78 : Nat.Prime 3235628493052621201 :=
  pock_of 3235628493052621201 ((3235628493052621201 - 1) / fprod [(898785692514617, 1)]) 2 62 [(898785692514617, 1)] ⟨c77, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c79 : Nat.Prime 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942374889347 :=
  bls_of 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942374889347 ((18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942374889347 - 1) / fprod [(2267372681809838168831, 1), (2, 1), (3, 1), (11, 2), (23, 1), (12805699, 1), (550970447, 1), (26670054353, 1), (137693612217289, 1), (3235628493052621201, 1)]) 2 822 1512286671702128955773310714042123258787136309169307131222849608484284034430602932284 [(2267372681809838168831, 1), (2, 1), (3, 1), (11, 2), (23, 1), (12805699, 1), (550970447, 1), (26670054353, 1), (137693612217289, 1), (3235628493052621201, 1)] ⟨c63, s2, s3, s43, s64, c67, c70, c72, c74, c78, trivial⟩ (by decide +kernel)

theorem s80 : Nat.Prime 57787 := by norm_num

set_option maxHeartbeats 0 in
theorem c81 : Nat.Prime 5512186357 :=
  bls_of 5512186357 ((5512186357 - 1) / fprod [(57787, 1)]) 2 33 37600 [(57787, 1)] ⟨s80, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c82 : Nat.Prime 88194981713 :=
  pock_of 88194981713 ((88194981713 - 1) / fprod [(5512186357, 1)]) 2 37 [(5512186357, 1)] ⟨c81, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c83 : Nat.Prime 9172278098153 :=
  pock_of 9172278098153 ((9172278098153 - 1) / fprod [(88194981713, 1)]) 2 44 [(88194981713, 1)] ⟨c82, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c84 : Nat.Prime 5332487317923209611 :=
  pock_of 5332487317923209611 ((5332487317923209611 - 1) / fprod [(9172278098153, 1)]) 2 63 [(9172278098153, 1)] ⟨c83, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c85 : Nat.Prime 44110335093860789902193 :=
  pock_of 44110335093860789902193 ((44110335093860789902193 - 1) / fprod [(5332487317923209611, 1)]) 2 76 [(5332487317923209611, 1)] ⟨c84, trivial⟩ (by decide +kernel)

theorem s86 : Nat.Prime 31 := by norm_num

theorem s87 : Nat.Prime 43 := by norm_num

theorem s88 : Nat.Prime 11621 := by norm_num

theorem s89 : Nat.Prime 48571 := by norm_num

set_option maxHeartbeats 0 in
theorem c90 : Nat.Prime 65570851 :=
  pock_of 65570851 ((65570851 - 1) / fprod [(48571, 1)]) 2 26 [(48571, 1)] ⟨s89, trivial⟩ (by decide +kernel)

theorem s91 : Nat.Prime 50909 := by norm_num

set_option maxHeartbeats 0 in
theorem c92 : Nat.Prime 815663999 :=
  pock_of 815663999 ((815663999 - 1) / fprod [(50909, 1)]) 2 30 [(50909, 1)] ⟨s91, trivial⟩ (by decide +kernel)

theorem s93 : Nat.Prime 35171 := by norm_num

set_option maxHeartbeats 0 in
theorem c94 : Nat.Prime 16952423 :=
  pock_of 16952423 ((16952423 - 1) / fprod [(35171, 1)]) 2 25 [(35171, 1)] ⟨s93, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c95 : Nat.Prime 4170296059 :=
  pock_of 4170296059 ((4170296059 - 1) / fprod [(16952423, 1)]) 2 32 [(16952423, 1)] ⟨c94, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c96 : Nat.Prime 6541320711821851243960447499728633629602519918046120583455051103458665395224862061430706288229750945473135655578471215371136467669203086263583216263389 :=
  bls_of 6541320711821851243960447499728633629602519918046120583455051103458665395224862061430706288229750945473135655578471215371136467669203086263583216263389 ((6541320711821851243960447499728633629602519918046120583455051103458665395224862061430706288229750945473135655578471215371136467669203086263583216263389 - 1) / fprod [(44110335093860789902193, 1), (2, 2), (3, 1), (7, 1), (31, 1), (43, 1), (11621, 1), (65570851, 1), (815663999, 1), (4170296059, 1)]) 2 501 8336371490380311065628421929184265150836158292768832892292 [(44110335093860789902193, 1), (2, 2), (3, 1), (7, 1), (31, 1), (43, 1), (11621, 1), (65570851, 1), (815663999, 1), (4170296059, 1)] ⟨c85, s2, s3, s4, s86, s87, s88, c90, c92, c95, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c97 : Nat.Prime 1932025562059067275816854545830567910082845438123587699447908873984278477944893069609670318530869855245823883682559433878889458930338402374478454322552646042586234725104236693579879785663485067829 :=
  pock_of 1932025562059067275816854545830567910082845438123587699447908873984278477944893069609670318530869855245823883682559433878889458930338402374478454322552646042586234725104236693579879785663485067829 ((1932025562059067275816854545830567910082845438123587699447908873984278477944893069609670318530869855245823883682559433878889458930338402374478454322552646042586234725104236693579879785663485067829 - 1) / fprod [(6541320711821851243960447499728633629602519918046120583455051103458665395224862061430706288229750945473135655578471215371136467669203086263583216263389, 1)]) 2 649 [(6541320711821851243960447499728633629602519918046120583455051103458665395224862061430706288229750945473135655578471215371136467669203086263583216263389, 1)] ⟨c96, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c98 : Nat.Prime 250003001672601993989284654368198722491802641520557371554125225782475330737935977702811155572680155260086964725004497568069377822698790607462132023280834506022791191344743939720001329822894657989975397320030682049327559 :=
  pock_of 250003001672601993989284654368198722491802641520557371554125225782475330737935977702811155572680155260086964725004497568069377822698790607462132023280834506022791191344743939720001329822894657989975397320030682049327559 ((250003001672601993989284654368198722491802641520557371554125225782475330737935977702811155572680155260086964725004497568069377822698790607462132023280834506022791191344743939720001329822894657989975397320030682049327559 - 1) / fprod [(1932025562059067275816854545830567910082845438123587699447908873984278477944893069609670318530869855245823883682559433878889458930338402374478454322552646042586234725104236693579879785663485067829, 1)]) 2 726 [(1932025562059067275816854545830567910082845438123587699447908873984278477944893069609670318530869855245823883682559433878889458930338402374478454322552646042586234725104236693579879785663485067829, 1)] ⟨c97, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c99 : Nat.Prime 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234987088680409 :=
  pock_of 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234987088680409 ((11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234987088680409 - 1) / fprod [(250003001672601993989284654368198722491802641520557371554125225782475330737935977702811155572680155260086964725004497568069377822698790607462132023280834506022791191344743939720001329822894657989975397320030682049327559, 1)]) 2 831 [(250003001672601993989284654368198722491802641520557371554125225782475330737935977702811155572680155260086964725004497568069377822698790607462132023280834506022791191344743939720001329822894657989975397320030682049327559, 1)] ⟨c98, trivial⟩ (by decide +kernel)

theorem s100 : Nat.Prime 3209 := by norm_num

set_option maxHeartbeats 0 in
theorem c101 : Nat.Prime 6185392427 :=
  bls_of 6185392427 ((6185392427 - 1) / fprod [(3209, 1)]) 2 33 2113 [(3209, 1)] ⟨s100, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c102 : Nat.Prime 475101218108311119561497 :=
  bls_of 475101218108311119561497 ((475101218108311119561497 - 1) / fprod [(6185392427, 1)]) 2 79 6180408988 [(6185392427, 1)] ⟨c101, trivial⟩ (by decide +kernel)

theorem s103 : Nat.Prime 257 := by norm_num

theorem s104 : Nat.Prime 69151 := by norm_num

set_option maxHeartbeats 0 in
theorem c105 : Nat.Prime 191548271 :=
  pock_of 191548271 ((191548271 - 1) / fprod [(69151, 1)]) 2 28 [(69151, 1)] ⟨s104, trivial⟩ (by decide +kernel)

theorem s106 : Nat.Prime 34981 := by norm_num

set_option maxHeartbeats 0 in
theorem c107 : Nat.Prime 7555897 :=
  pock_of 7555897 ((7555897 - 1) / fprod [(34981, 1)]) 2 23 [(34981, 1)] ⟨s106, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c108 : Nat.Prime 2641012678411 :=
  pock_of 2641012678411 ((2641012678411 - 1) / fprod [(7555897, 1)]) 2 42 [(7555897, 1)] ⟨c107, trivial⟩ (by decide +kernel)

theorem s109 : Nat.Prime 2797 := by norm_num

set_option maxHeartbeats 0 in
theorem c110 : Nat.Prime 3423529 :=
  pock_of 3423529 ((3423529 - 1) / fprod [(2797, 1)]) 2 22 [(2797, 1)] ⟨s109, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c111 : Nat.Prime 120595582413023 :=
  bls_of 120595582413023 ((120595582413023 - 1) / fprod [(3423529, 1)]) 2 47 990227 [(3423529, 1)] ⟨c110, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c112 : Nat.Prime 2411911648260461 :=
  pock_of 2411911648260461 ((2411911648260461 - 1) / fprod [(120595582413023, 1)]) 2 52 [(120595582413023, 1)] ⟨c111, trivial⟩ (by decide +kernel)

theorem s113 : Nat.Prime 16103 := by norm_num

set_option maxHeartbeats 0 in
theorem c114 : Nat.Prime 39909031081 :=
  bls_of 39909031081 ((39909031081 - 1) / fprod [(16103, 1)]) 2 36 14600 [(16103, 1)] ⟨s113, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c115 : Nat.Prime 6930921609775109 :=
  pock_of 6930921609775109 ((6930921609775109 - 1) / fprod [(39909031081, 1)]) 2 53 [(39909031081, 1)] ⟨c114, trivial⟩ (by decide +kernel)

theorem s116 : Nat.Prime 119389 := by norm_num

set_option maxHeartbeats 0 in
theorem c117 : Nat.Prime 65663951 :=
  pock_of 65663951 ((65663951 - 1) / fprod [(119389, 1)]) 2 26 [(119389, 1)] ⟨s116, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c118 : Nat.Prime 16709504166363079 :=
  bls_of 16709504166363079 ((16709504166363079 - 1) / fprod [(65663951, 1)]) 2 54 57478124 [(65663951, 1)] ⟨c117, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c119 : Nat.Prime 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976153092481 :=
  bls_of 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976153092481 ((7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976153092481 - 1) / fprod [(475101218108311119561497, 1), (2, 7), (5, 1), (43, 1), (257, 1), (191548271, 1), (2641012678411, 1), (2411911648260461, 1), (6930921609775109, 1), (16709504166363079, 1)]) 3 840 379195750300161429730013692949314556163349760450030095332853387912887430476976288674903839347936510 [(475101218108311119561497, 1), (2, 7), (5, 1), (43, 1), (257, 1), (191548271, 1), (2641012678411, 1), (2411911648260461, 1), (6930921609775109, 1), (16709504166363079, 1)] ⟨c102, s2, s15, s87, s103, c105, c108, c112, c115, c118, trivial⟩ (by decide +kernel)

theorem s120 : Nat.Prime 742549 := by norm_num

set_option maxHeartbeats 0 in
theorem c121 : Nat.Prime 18660606853129 :=
  bls_of 18660606853129 ((18660606853129 - 1) / fprod [(742549, 1)]) 2 45 626354 [(742549, 1)] ⟨s120, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c122 : Nat.Prime 6757518450984282832133243 :=
  pock_of 6757518450984282832133243 ((6757518450984282832133243 - 1) / fprod [(18660606853129, 1)]) 2 83 [(18660606853129, 1)] ⟨c121, trivial⟩ (by decide +kernel)

theorem s123 : Nat.Prime 26177 := by norm_num

theorem s124 : Nat.Prime 62297 := by norm_num

theorem s125 : Nat.Prime 143813 := by norm_num

theorem s126 : Nat.Prime 17681 := by norm_num

set_option maxHeartbeats 0 in
theorem c127 : Nat.Prime 283886137 :=
  pock_of 283886137 ((283886137 - 1) / fprod [(17681, 1)]) 2 29 [(17681, 1)] ⟨s126, trivial⟩ (by decide +kernel)

theorem s128 : Nat.Prime 4273 := by norm_num

set_option maxHeartbeats 0 in
theorem c129 : Nat.Prime 1250262709 :=
  bls_of 1250262709 ((1250262709 - 1) / fprod [(4273, 1)]) 2 31 2031 [(4273, 1)] ⟨s128, trivial⟩ (by decide +kernel)

theorem s130 : Nat.Prime 508901 := by norm_num

set_option maxHeartbeats 0 in
theorem c131 : Nat.Prime 121052280871 :=
  pock_of 121052280871 ((121052280871 - 1) / fprod [(508901, 1)]) 2 37 [(508901, 1)] ⟨s130, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c132 : Nat.Prime 93843359699625331 :=
  pock_of 93843359699625331 ((93843359699625331 - 1) / fprod [(121052280871, 1)]) 2 57 [(121052280871, 1)] ⟨c131, trivial⟩ (by decide +kernel)

theorem s133 : Nat.Prime 4337 := by norm_num

set_option maxHeartbeats 0 in
theorem c134 : Nat.Prime 299834159 :=
  bls_of 299834159 ((299834159 - 1) / fprod [(4337, 1)]) 2 29 4078 [(4337, 1)] ⟨s133, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c135 : Nat.Prime 12593034679 :=
  pock_of 12593034679 ((12593034679 - 1) / fprod [(299834159, 1)]) 2 34 [(299834159, 1)] ⟨c134, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c136 : Nat.Prime 4394338331136987441667 :=
  bls_of 4394338331136987441667 ((4394338331136987441667 - 1) / fprod [(12593034679, 1)]) 2 72 8937974720 [(12593034679, 1)] ⟨c135, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c137 : Nat.Prime 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228253391707 :=
  bls_of 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228253391707 ((4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228253391707 - 1) / fprod [(6757518450984282832133243, 1), (2, 1), (26177, 1), (62297, 1), (143813, 1), (283886137, 1), (1250262709, 1), (93843359699625331, 1), (4394338331136987441667, 1)]) 2 850 58514069835772649359629661677790563976412324869978411329041198501978487990166072745238406427410 [(6757518450984282832133243, 1), (2, 1), (26177, 1), (62297, 1), (143813, 1), (283886137, 1), (1250262709, 1), (93843359699625331, 1), (4394338331136987441667, 1)] ⟨c122, s2, s123, s124, s125, c127, c129, c132, c136, trivial⟩ (by decide +kernel)

theorem s138 : Nat.Prime 1409 := by norm_num

set_option maxHeartbeats 0 in
theorem c139 : Nat.Prime 36786173 :=
  bls_of 36786173 ((36786173 - 1) / fprod [(1409, 1)]) 2 26 745 [(1409, 1)] ⟨s138, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c140 : Nat.Prime 55668368456209 :=
  pock_of 55668368456209 ((55668368456209 - 1) / fprod [(36786173, 1)]) 2 46 [(36786173, 1)] ⟨c139, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c141 : Nat.Prime 118368562875548429849321458230889 :=
  bls_of 118368562875548429849321458230889 ((118368562875548429849321458230889 - 1) / fprod [(55668368456209, 1)]) 2 107 7363702826867 [(55668368456209, 1)] ⟨c140, trivial⟩ (by decide +kernel)

theorem s142 : Nat.Prime 47 := by norm_num

theorem s143 : Nat.Prime 9479 := by norm_num

theorem s144 : Nat.Prime 10949 := by norm_num

set_option maxHeartbeats 0 in
theorem c145 : Nat.Prime 2669672773 :=
  bls_of 2669672773 ((2669672773 - 1) / fprod [(10949, 1)]) 2 32 2949 [(10949, 1)] ⟨s144, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c146 : Nat.Prime 380519139026783 :=
  pock_of 380519139026783 ((380519139026783 - 1) / fprod [(2669672773, 1)]) 2 49 [(2669672773, 1)] ⟨c145, trivial⟩ (by decide +kernel)

theorem s147 : Nat.Prime 47297 := by norm_num

set_option maxHeartbeats 0 in
theorem c148 : Nat.Prime 10848702079 :=
  bls_of 10848702079 ((10848702079 - 1) / fprod [(47297, 1)]) 2 34 40185 [(47297, 1)] ⟨s147, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c149 : Nat.Prime 9663177613211039 :=
  pock_of 9663177613211039 ((9663177613211039 - 1) / fprod [(10848702079, 1)]) 2 54 [(10848702079, 1)] ⟨c148, trivial⟩ (by decide +kernel)

theorem s150 : Nat.Prime 21943 := by norm_num

set_option maxHeartbeats 0 in
theorem c151 : Nat.Prime 56437397 :=
  pock_of 56437397 ((56437397 - 1) / fprod [(21943, 1)]) 2 26 [(21943, 1)] ⟨s150, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c152 : Nat.Prime 28986585723583 :=
  pock_of 28986585723583 ((28986585723583 - 1) / fprod [(56437397, 1)]) 2 45 [(56437397, 1)] ⟨c151, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c153 : Nat.Prime 1154825575227546721 :=
  pock_of 1154825575227546721 ((1154825575227546721 - 1) / fprod [(28986585723583, 1)]) 2 61 [(28986585723583, 1)] ⟨c152, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c154 : Nat.Prime 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146964681387 :=
  bls_of 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146964681387 ((2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146964681387 - 1) / fprod [(118368562875548429849321458230889, 1), (2, 1), (3, 1), (47, 1), (9479, 1), (380519139026783, 1), (9663177613211039, 1), (1154825575227546721, 1)]) 2 859 1173421704328049021164489224435774526382875645930754535584989618840523091601075004031570 [(118368562875548429849321458230889, 1), (2, 1), (3, 1), (47, 1), (9479, 1), (380519139026783, 1), (9663177613211039, 1), (1154825575227546721, 1)] ⟨c141, s2, s3, s142, s143, c146, c149, c153, trivial⟩ (by decide +kernel)

theorem s155 : Nat.Prime 137 := by norm_num

set_option maxHeartbeats 0 in
theorem c156 : Nat.Prime 630280009 :=
  bls_of 630280009 ((630280009 - 1) / fprod [(137, 1), (2, 3)]) 11 30 767 [(137, 1), (2, 3)] ⟨s155, s2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c157 : Nat.Prime 24803182322180077531337 :=
  bls_of 24803182322180077531337 ((24803182322180077531337 - 1) / fprod [(630280009, 1)]) 2 75 477403779 [(630280009, 1)] ⟨c156, trivial⟩ (by decide +kernel)

theorem s158 : Nat.Prime 1489 := by norm_num

set_option maxHeartbeats 0 in
theorem c159 : Nat.Prime 13755383 :=
  bls_of 13755383 ((13755383 - 1) / fprod [(1489, 1)]) 2 24 303 [(1489, 1)] ⟨s158, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c160 : Nat.Prime 27510767 :=
  pock_of 27510767 ((27510767 - 1) / fprod [(13755383, 1)]) 2 25 [(13755383, 1)] ⟨c159, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c161 : Nat.Prime 40165719821 :=
  pock_of 40165719821 ((40165719821 - 1) / fprod [(27510767, 1)]) 2 36 [(27510767, 1)] ⟨c160, trivial⟩ (by decide +kernel)

theorem s162 : Nat.Prime 137743 := by norm_num

set_option maxHeartbeats 0 in
theorem c163 : Nat.Prime 5276934331 :=
  pock_of 5276934331 ((5276934331 - 1) / fprod [(137743, 1)]) 2 33 [(137743, 1)] ⟨s162, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c164 : Nat.Prime 74278127643157 :=
  pock_of 74278127643157 ((74278127643157 - 1) / fprod [(5276934331, 1)]) 2 47 [(5276934331, 1)] ⟨c163, trivial⟩ (by decide +kernel)

theorem s165 : Nat.Prime 577637 := by norm_num

set_option maxHeartbeats 0 in
theorem c166 : Nat.Prime 329452766596972033 :=
  bls_of 329452766596972033 ((329452766596972033 - 1) / fprod [(577637, 1), (2, 9)]) 5 59 226705970 [(577637, 1), (2, 9)] ⟨s165, s2, trivial⟩ (by decide +kernel)

theorem s167 : Nat.Prime 131969 := by norm_num

set_option maxHeartbeats 0 in
theorem c168 : Nat.Prime 6334513 :=
  pock_of 6334513 ((6334513 - 1) / fprod [(131969, 1)]) 2 23 [(131969, 1)] ⟨s167, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c169 : Nat.Prime 242115706895260922149 :=
  bls_of 242115706895260922149 ((242115706895260922149 - 1) / fprod [(6334513, 1)]) 2 68 4238492 [(6334513, 1)] ⟨c168, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c170 : Nat.Prime 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587487114691 :=
  bls_of 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587487114691 ((1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587487114691 - 1) / fprod [(24803182322180077531337, 1), (2, 1), (3, 1), (5, 1), (7, 1), (40165719821, 1), (74278127643157, 1), (329452766596972033, 1), (242115706895260922149, 1)]) 3 868 426489045108947931070807427381498777466170329283588625481862659105786281036645968533007 [(24803182322180077531337, 1), (2, 1), (3, 1), (5, 1), (7, 1), (40165719821, 1), (74278127643157, 1), (329452766596972033, 1), (242115706895260922149, 1)] ⟨c157, s2, s3, s15, s4, c161, c164, c166, c169, trivial⟩ (by decide +kernel)

theorem s171 : Nat.Prime 2741 := by norm_num

theorem s172 : Nat.Prime 29 := by norm_num

set_option maxHeartbeats 0 in
theorem c173 : Nat.Prime 187687489236706619 :=
  bls_of 187687489236706619 ((187687489236706619 - 1) / fprod [(2741, 1), (2, 1), (29, 1), (37, 1)]) 2 58 2801848 [(2741, 1), (2, 1), (29, 1), (37, 1)] ⟨s171, s2, s172, s34, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c174 : Nat.Prime 26046920745377909273287357693 :=
  pock_of 26046920745377909273287357693 ((26046920745377909273287357693 - 1) / fprod [(187687489236706619, 1)]) 2 95 [(187687489236706619, 1)] ⟨c173, trivial⟩ (by decide +kernel)

theorem s175 : Nat.Prime 15971 := by norm_num

set_option maxHeartbeats 0 in
theorem c176 : Nat.Prime 25042529 :=
  pock_of 25042529 ((25042529 - 1) / fprod [(15971, 1)]) 2 25 [(15971, 1)] ⟨s175, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c177 : Nat.Prime 5798225919888324076369 :=
  bls_of 5798225919888324076369 ((5798225919888324076369 - 1) / fprod [(25042529, 1)]) 2 73 24048258 [(25042529, 1)] ⟨c176, trivial⟩ (by decide +kernel)

theorem s178 : Nat.Prime 11311 := by norm_num

set_option maxHeartbeats 0 in
theorem c179 : Nat.Prime 11107403 :=
  pock_of 11107403 ((11107403 - 1) / fprod [(11311, 1)]) 2 24 [(11311, 1)] ⟨s178, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c180 : Nat.Prime 285637975549 :=
  pock_of 285637975549 ((285637975549 - 1) / fprod [(11107403, 1)]) 2 39 [(11107403, 1)] ⟨c179, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c181 : Nat.Prime 7869196299371563928567 :=
  pock_of 7869196299371563928567 ((7869196299371563928567 - 1) / fprod [(285637975549, 1)]) 2 73 [(285637975549, 1)] ⟨c180, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c182 : Nat.Prime 1815129659376137326530091823436089936758820577502486107844498723164464380399862811151084568477351198726071139805043512530045752505563707680690891864822293418304371 :=
  bls_of 1815129659376137326530091823436089936758820577502486107844498723164464380399862811151084568477351198726071139805043512530045752505563707680690891864822293418304371 ((1815129659376137326530091823436089936758820577502486107844498723164464380399862811151084568477351198726071139805043512530045752505563707680690891864822293418304371 - 1) / fprod [(26046920745377909273287357693, 1), (2, 1), (5, 1), (5798225919888324076369, 1), (7869196299371563928567, 1)]) 2 540 4797720253493957653624243798534324765961223439356203951094560793151475862 [(26046920745377909273287357693, 1), (2, 1), (5, 1), (5798225919888324076369, 1), (7869196299371563928567, 1)] ⟨c174, s2, s15, c177, c181, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c183 : Nat.Prime 556978795502827231474564550847127360209213614208035600387797327912393429792831926607150204882894834436794869211815750289925131800069985853777623046532332261010301482710867276859130972604160751320384670141130962582629579043073086373 :=
  pock_of 556978795502827231474564550847127360209213614208035600387797327912393429792831926607150204882894834436794869211815750289925131800069985853777623046532332261010301482710867276859130972604160751320384670141130962582629579043073086373 ((556978795502827231474564550847127360209213614208035600387797327912393429792831926607150204882894834436794869211815750289925131800069985853777623046532332261010301482710867276859130972604160751320384670141130962582629579043073086373 - 1) / fprod [(1815129659376137326530091823436089936758820577502486107844498723164464380399862811151084568477351198726071139805043512530045752505563707680690891864822293418304371, 1)]) 2 767 [(1815129659376137326530091823436089936758820577502486107844498723164464380399862811151084568477351198726071139805043512530045752505563707680690891864822293418304371, 1)] ⟨c182, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c184 : Nat.Prime 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411563932179 :=
  pock_of 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411563932179 ((1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411563932179 - 1) / fprod [(556978795502827231474564550847127360209213614208035600387797327912393429792831926607150204882894834436794869211815750289925131800069985853777623046532332261010301482710867276859130972604160751320384670141130962582629579043073086373, 1)]) 2 878 [(556978795502827231474564550847127360209213614208035600387797327912393429792831926607150204882894834436794869211815750289925131800069985853777623046532332261010301482710867276859130972604160751320384670141130962582629579043073086373, 1)] ⟨c183, trivial⟩ (by decide +kernel)

theorem s185 : Nat.Prime 51479 := by norm_num

set_option maxHeartbeats 0 in
theorem c186 : Nat.Prime 3555139741 :=
  bls_of 3555139741 ((3555139741 - 1) / fprod [(51479, 1)]) 2 32 17580 [(51479, 1)] ⟨s185, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c187 : Nat.Prime 8852516866374691817 :=
  pock_of 8852516866374691817 ((8852516866374691817 - 1) / fprod [(3555139741, 1)]) 2 63 [(3555139741, 1)] ⟨c186, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c188 : Nat.Prime 122244139832262128060198491 :=
  pock_of 122244139832262128060198491 ((122244139832262128060198491 - 1) / fprod [(8852516866374691817, 1)]) 2 87 [(8852516866374691817, 1)] ⟨c187, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c189 : Nat.Prime 1139070894957018509264929539139 :=
  pock_of 1139070894957018509264929539139 ((1139070894957018509264929539139 - 1) / fprod [(122244139832262128060198491, 1)]) 2 100 [(122244139832262128060198491, 1)] ⟨c188, trivial⟩ (by decide +kernel)

theorem s190 : Nat.Prime 2957 := by norm_num

theorem s191 : Nat.Prime 189149 := by norm_num

theorem s192 : Nat.Prime 1907 := by norm_num

set_option maxHeartbeats 0 in
theorem c193 : Nat.Prime 5068807 :=
  bls_of 5068807 ((5068807 - 1) / fprod [(1907, 1)]) 2 23 750 [(1907, 1)] ⟨s192, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c194 : Nat.Prime 91390590211 :=
  pock_of 91390590211 ((91390590211 - 1) / fprod [(5068807, 1)]) 2 37 [(5068807, 1)] ⟨c193, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c195 : Nat.Prime 1462249443377 :=
  pock_of 1462249443377 ((1462249443377 - 1) / fprod [(91390590211, 1)]) 2 41 [(91390590211, 1)] ⟨c194, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c196 : Nat.Prime 346272366187220617 :=
  pock_of 346272366187220617 ((346272366187220617 - 1) / fprod [(1462249443377, 1)]) 2 59 [(1462249443377, 1)] ⟨c195, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c197 : Nat.Prime 15422344436996007411863231 :=
  pock_of 15422344436996007411863231 ((15422344436996007411863231 - 1) / fprod [(346272366187220617, 1)]) 2 84 [(346272366187220617, 1)] ⟨c196, trivial⟩ (by decide +kernel)

theorem s198 : Nat.Prime 20549 := by norm_num

set_option maxHeartbeats 0 in
theorem c199 : Nat.Prime 43357568041 :=
  bls_of 43357568041 ((43357568041 - 1) / fprod [(20549, 1)]) 2 36 13961 [(20549, 1)] ⟨s198, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c200 : Nat.Prime 86359251247748285709578911 :=
  bls_of 86359251247748285709578911 ((86359251247748285709578911 - 1) / fprod [(43357568041, 1)]) 2 87 31902891051 [(43357568041, 1)] ⟨c199, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c201 : Nat.Prime 450808612488187008417075200111405567951332851115620771844579412265887326501260090327076505675314268548348582262591487607067277433618713105441792960623131325354852105828649005002614935339442244505396013005144251091111440073003485194888617 :=
  bls_of 450808612488187008417075200111405567951332851115620771844579412265887326501260090327076505675314268548348582262591487607067277433618713105441792960623131325354852105828649005002614935339442244505396013005144251091111440073003485194888617 ((450808612488187008417075200111405567951332851115620771844579412265887326501260090327076505675314268548348582262591487607067277433618713105441792960623131325354852105828649005002614935339442244505396013005144251091111440073003485194888617 - 1) / fprod [(1139070894957018509264929539139, 1), (2, 3), (2957, 1), (189149, 1), (15422344436996007411863231, 1), (86359251247748285709578911, 1)]) 3 787 894791940191836419267129852266193244857342068052906447230592958196437682315477012449962598 [(1139070894957018509264929539139, 1), (2, 3), (2957, 1), (189149, 1), (15422344436996007411863231, 1), (86359251247748285709578911, 1)] ⟨c189, s2, s190, s191, c197, c200, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c202 : Nat.Prime 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543306848647 :=
  pock_of 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543306848647 ((701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543306848647 - 1) / fprod [(450808612488187008417075200111405567951332851115620771844579412265887326501260090327076505675314268548348582262591487607067277433618713105441792960623131325354852105828649005002614935339442244505396013005144251091111440073003485194888617, 1)]) 2 887 [(450808612488187008417075200111405567951332851115620771844579412265887326501260090327076505675314268548348582262591487607067277433618713105441792960623131325354852105828649005002614935339442244505396013005144251091111440073003485194888617, 1)] ⟨c201, trivial⟩ (by decide +kernel)

theorem s203 : Nat.Prime 347 := by norm_num

set_option maxHeartbeats 0 in
theorem c204 : Nat.Prime 2118089 :=
  bls_of 2118089 ((2118089 - 1) / fprod [(347, 1)]) 2 22 204 [(347, 1)] ⟨s203, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c205 : Nat.Prime 114376807 :=
  pock_of 114376807 ((114376807 - 1) / fprod [(2118089, 1)]) 2 27 [(2118089, 1)] ⟨c204, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c206 : Nat.Prime 760265838679597 :=
  pock_of 760265838679597 ((760265838679597 - 1) / fprod [(114376807, 1)]) 2 50 [(114376807, 1)] ⟨c205, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c207 : Nat.Prime 7249273327217993396834863 :=
  pock_of 7249273327217993396834863 ((7249273327217993396834863 - 1) / fprod [(760265838679597, 1)]) 2 83 [(760265838679597, 1)] ⟨c206, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c208 : Nat.Prime 1454447189833817060267923905221775882943728049823 :=
  pock_of 1454447189833817060267923905221775882943728049823 ((1454447189833817060267923905221775882943728049823 - 1) / fprod [(7249273327217993396834863, 1)]) 2 160 [(7249273327217993396834863, 1)] ⟨c207, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c209 : Nat.Prime 6256979450566246975858438995003491864492132096128752373 :=
  pock_of 6256979450566246975858438995003491864492132096128752373 ((6256979450566246975858438995003491864492132096128752373 - 1) / fprod [(1454447189833817060267923905221775882943728049823, 1)]) 2 183 [(1454447189833817060267923905221775882943728049823, 1)] ⟨c208, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c210 : Nat.Prime 4481198999757693920859176534155953918143416997511118928707302453037479830797519 :=
  pock_of 4481198999757693920859176534155953918143416997511118928707302453037479830797519 ((4481198999757693920859176534155953918143416997511118928707302453037479830797519 - 1) / fprod [(6256979450566246975858438995003491864492132096128752373, 1)]) 2 262 [(6256979450566246975858438995003491864492132096128752373, 1)] ⟨c209, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c211 : Nat.Prime 4049816028647336812370251088158313971961687998456120676623127111791038228774266799367215346711 :=
  pock_of 4049816028647336812370251088158313971961687998456120676623127111791038228774266799367215346711 ((4049816028647336812370251088158313971961687998456120676623127111791038228774266799367215346711 - 1) / fprod [(4481198999757693920859176534155953918143416997511118928707302453037479830797519, 1)]) 2 311 [(4481198999757693920859176534155953918143416997511118928707302453037479830797519, 1)] ⟨c210, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c212 : Nat.Prime 16705124410688752820131290771787436277426950750342736799503588457685478322696949869524684536763366324716143225291545096392390412204367817334488961306192351205998670561 :=
  pock_of 16705124410688752820131290771787436277426950750342736799503588457685478322696949869524684536763366324716143225291545096392390412204367817334488961306192351205998670561 ((16705124410688752820131290771787436277426950750342736799503588457685478322696949869524684536763366324716143225291545096392390412204367817334488961306192351205998670561 - 1) / fprod [(4049816028647336812370251088158313971961687998456120676623127111791038228774266799367215346711, 1)]) 2 553 [(4049816028647336812370251088158313971961687998456120676623127111791038228774266799367215346711, 1)] ⟨c211, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c213 : Nat.Prime 9150558990030524413912874782146482173450536891976504957605601924808214607811386140449961462546593665403923835194120157097762655784511600557524795635236928533443434335265471679679916650830838287035409657911681121503832297 :=
  pock_of 9150558990030524413912874782146482173450536891976504957605601924808214607811386140449961462546593665403923835194120157097762655784511600557524795635236928533443434335265471679679916650830838287035409657911681121503832297 ((9150558990030524413912874782146482173450536891976504957605601924808214607811386140449961462546593665403923835194120157097762655784511600557524795635236928533443434335265471679679916650830838287035409657911681121503832297 - 1) / fprod [(16705124410688752820131290771787436277426950750342736799503588457685478322696949869524684536763366324716143225291545096392390412204367817334488961306192351205998670561, 1)]) 2 731 [(16705124410688752820131290771787436277426950750342736799503588457685478322696949869524684536763366324716143225291545096392390412204367817334488961306192351205998670561, 1)] ⟨c212, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c214 : Nat.Prime 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391510501293 :=
  pock_of 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391510501293 ((454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391510501293 - 1) / fprod [(9150558990030524413912874782146482173450536891976504957605601924808214607811386140449961462546593665403923835194120157097762655784511600557524795635236928533443434335265471679679916650830838287035409657911681121503832297, 1)]) 2 896 [(9150558990030524413912874782146482173450536891976504957605601924808214607811386140449961462546593665403923835194120157097762655784511600557524795635236928533443434335265471679679916650830838287035409657911681121503832297, 1)] ⟨c213, trivial⟩ (by decide +kernel)

theorem s215 : Nat.Prime 31079 := by norm_num

theorem s216 : Nat.Prime 7549 := by norm_num

set_option maxHeartbeats 0 in
theorem c217 : Nat.Prime 118345253822143330572463 :=
  bls_of 118345253822143330572463 ((118345253822143330572463 - 1) / fprod [(31079, 1), (2, 1), (3, 1), (7549, 1)]) 3 77 208647714 [(31079, 1), (2, 1), (3, 1), (7549, 1)] ⟨s215, s2, s3, s216, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c218 : Nat.Prime 14010894600003548906473894571 :=
  pock_of 14010894600003548906473894571 ((14010894600003548906473894571 - 1) / fprod [(118345253822143330572463, 1)]) 2 94 [(118345253822143330572463, 1)] ⟨c217, trivial⟩ (by decide +kernel)

theorem s219 : Nat.Prime 139 := by norm_num

theorem s220 : Nat.Prime 479 := by norm_num

set_option maxHeartbeats 0 in
theorem c221 : Nat.Prime 29583041 :=
  bls_of 29583041 ((29583041 - 1) / fprod [(479, 1)]) 2 25 447 [(479, 1)] ⟨s220, trivial⟩ (by decide +kernel)

theorem s222 : Nat.Prime 3823 := by norm_num

set_option maxHeartbeats 0 in
theorem c223 : Nat.Prime 1781519 :=
  pock_of 1781519 ((1781519 - 1) / fprod [(3823, 1)]) 2 21 [(3823, 1)] ⟨s222, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c224 : Nat.Prime 21378229 :=
  pock_of 21378229 ((21378229 - 1) / fprod [(1781519, 1)]) 2 25 [(1781519, 1)] ⟨c223, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c225 : Nat.Prime 890332304886179 :=
  bls_of 890332304886179 ((890332304886179 - 1) / fprod [(21378229, 1)]) 2 50 20268452 [(21378229, 1)] ⟨c224, trivial⟩ (by decide +kernel)

theorem s226 : Nat.Prime 260461 := by norm_num

set_option maxHeartbeats 0 in
theorem c227 : Nat.Prime 9376597 :=
  pock_of 9376597 ((9376597 - 1) / fprod [(260461, 1)]) 2 24 [(260461, 1)] ⟨s226, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c228 : Nat.Prime 240265921529 :=
  pock_of 240265921529 ((240265921529 - 1) / fprod [(9376597, 1)]) 2 38 [(9376597, 1)] ⟨c227, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c229 : Nat.Prime 39117777188368928626167641 :=
  bls_of 39117777188368928626167641 ((39117777188368928626167641 - 1) / fprod [(240265921529, 1)]) 2 86 150314512026 [(240265921529, 1)] ⟨c228, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c230 : Nat.Prime 3581171759429353738704512750104060141879507468403905257958824448274221181904861088951098256131625182118574533332374487310964345259268205620411587284193786359955045799934692565889946689282477673327429345391948115411506979911 :=
  bls_of 3581171759429353738704512750104060141879507468403905257958824448274221181904861088951098256131625182118574533332374487310964345259268205620411587284193786359955045799934692565889946689282477673327429345391948115411506979911 ((3581171759429353738704512750104060141879507468403905257958824448274221181904861088951098256131625182118574533332374487310964345259268205620411587284193786359955045799934692565889946689282477673327429345391948115411506979911 - 1) / fprod [(14010894600003548906473894571, 1), (2, 1), (5, 1), (13, 1), (139, 1), (29583041, 1), (890332304886179, 1), (39117777188368928626167641, 1)]) 11 740 255690092001264007440551620049924329541147311686531913397381098661349667540137226 [(14010894600003548906473894571, 1), (2, 1), (5, 1), (13, 1), (139, 1), (29583041, 1), (890332304886179, 1), (39117777188368928626167641, 1)] ⟨c218, s2, s15, s44, s219, c221, c225, c229, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c231 : Nat.Prime 253513533139189270996103244617728299075675784291984356256660672750545683235834449563369285781548150871995127619310418928160942627745455758170534507548064017551139676170246574229576342830518608511776001905261467593230418088555988486657846437293 :=
  pock_of 253513533139189270996103244617728299075675784291984356256660672750545683235834449563369285781548150871995127619310418928160942627745455758170534507548064017551139676170246574229576342830518608511776001905261467593230418088555988486657846437293 ((253513533139189270996103244617728299075675784291984356256660672750545683235834449563369285781548150871995127619310418928160942627745455758170534507548064017551139676170246574229576342830518608511776001905261467593230418088555988486657846437293 - 1) / fprod [(3581171759429353738704512750104060141879507468403905257958824448274221181904861088951098256131625182118574533332374487310964345259268205620411587284193786359955045799934692565889946689282477673327429345391948115411506979911, 1)]) 2 806 [(3581171759429353738704512750104060141879507468403905257958824448274221181904861088951098256131625182118574533332374487310964345259268205620411587284193786359955045799934692565889946689282477673327429345391948115411506979911, 1)] ⟨c230, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c232 : Nat.Prime 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481305809113 :=
  pock_of 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481305809113 ((296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481305809113 - 1) / fprod [(253513533139189270996103244617728299075675784291984356256660672750545683235834449563369285781548150871995127619310418928160942627745455758170534507548064017551139676170246574229576342830518608511776001905261467593230418088555988486657846437293, 1)]) 2 906 [(253513533139189270996103244617728299075675784291984356256660672750545683235834449563369285781548150871995127619310418928160942627745455758170534507548064017551139676170246574229576342830518608511776001905261467593230418088555988486657846437293, 1)] ⟨c231, trivial⟩ (by decide +kernel)

theorem s233 : Nat.Prime 89597 := by norm_num

set_option maxHeartbeats 0 in
theorem c234 : Nat.Prime 338139079 :=
  pock_of 338139079 ((338139079 - 1) / fprod [(89597, 1)]) 2 29 [(89597, 1)] ⟨s233, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c235 : Nat.Prime 5361496717603469 :=
  pock_of 5361496717603469 ((5361496717603469 - 1) / fprod [(338139079, 1)]) 2 53 [(338139079, 1)] ⟨c234, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c236 : Nat.Prime 16127382126551234753 :=
  pock_of 16127382126551234753 ((16127382126551234753 - 1) / fprod [(5361496717603469, 1)]) 2 64 [(5361496717603469, 1)] ⟨c235, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c237 : Nat.Prime 753256702005897796930536583 :=
  pock_of 753256702005897796930536583 ((753256702005897796930536583 - 1) / fprod [(16127382126551234753, 1)]) 2 90 [(16127382126551234753, 1)] ⟨c236, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c238 : Nat.Prime 765850594639215774597934304232648619497191 :=
  pock_of 765850594639215774597934304232648619497191 ((765850594639215774597934304232648619497191 - 1) / fprod [(753256702005897796930536583, 1)]) 2 140 [(753256702005897796930536583, 1)] ⟨c237, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c239 : Nat.Prime 20133860057761316363182226245113858981823093380347863 :=
  pock_of 20133860057761316363182226245113858981823093380347863 ((20133860057761316363182226245113858981823093380347863 - 1) / fprod [(765850594639215774597934304232648619497191, 1)]) 2 174 [(765850594639215774597934304232648619497191, 1)] ⟨c238, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c240 : Nat.Prime 13127276757660378268794811511814236056148656883986806677 :=
  pock_of 13127276757660378268794811511814236056148656883986806677 ((13127276757660378268794811511814236056148656883986806677 - 1) / fprod [(20133860057761316363182226245113858981823093380347863, 1)]) 2 184 [(20133860057761316363182226245113858981823093380347863, 1)] ⟨c239, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c241 : Nat.Prime 9702894161202183804162952789309338375260473195850888728425179071 :=
  pock_of 9702894161202183804162952789309338375260473195850888728425179071 ((9702894161202183804162952789309338375260473195850888728425179071 - 1) / fprod [(13127276757660378268794811511814236056148656883986806677, 1)]) 2 213 [(13127276757660378268794811511814236056148656883986806677, 1)] ⟨c240, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c242 : Nat.Prime 6496408650350630736636440361292165518177344969231620174329630837084219232658882479804234056117317 :=
  pock_of 6496408650350630736636440361292165518177344969231620174329630837084219232658882479804234056117317 ((6496408650350630736636440361292165518177344969231620174329630837084219232658882479804234056117317 - 1) / fprod [(9702894161202183804162952789309338375260473195850888728425179071, 1)]) 2 322 [(9702894161202183804162952789309338375260473195850888728425179071, 1)] ⟨c241, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c243 : Nat.Prime 76619750331575696507000478199927685715523043152464587639972529106153118299661300570012203548253285218305776303252683574925867036934078534935133447790741722248833939784047060698019043 :=
  pock_of 76619750331575696507000478199927685715523043152464587639972529106153118299661300570012203548253285218305776303252683574925867036934078534935133447790741722248833939784047060698019043 ((76619750331575696507000478199927685715523043152464587639972529106153118299661300570012203548253285218305776303252683574925867036934078534935133447790741722248833939784047060698019043 - 1) / fprod [(6496408650350630736636440361292165518177344969231620174329630837084219232658882479804234056117317, 1)]) 2 605 [(6496408650350630736636440361292165518177344969231620174329630837084219232658882479804234056117317, 1)] ⟨c242, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c244 : Nat.Prime 2220456443369572795003722034387960244297474489954286930127168653194753054528304594819826645449184358837725262367419551960421240178121519708997024025642479364740644309509654040112955837393637565509755521 :=
  pock_of 2220456443369572795003722034387960244297474489954286930127168653194753054528304594819826645449184358837725262367419551960421240178121519708997024025642479364740644309509654040112955837393637565509755521 ((2220456443369572795003722034387960244297474489954286930127168653194753054528304594819826645449184358837725262367419551960421240178121519708997024025642479364740644309509654040112955837393637565509755521 - 1) / fprod [(76619750331575696507000478199927685715523043152464587639972529106153118299661300570012203548253285218305776303252683574925867036934078534935133447790741722248833939784047060698019043, 1)]) 2 669 [(76619750331575696507000478199927685715523043152464587639972529106153118299661300570012203548253285218305776303252683574925867036934078534935133447790741722248833939784047060698019043, 1)] ⟨c243, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
theorem c245 : Nat.Prime 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024607580523 :=
  pock_of 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024607580523 ((195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024607580523 - 1) / fprod [(2220456443369572795003722034387960244297474489954286930127168653194753054528304594819826645449184358837725262367419551960421240178121519708997024025642479364740644309509654040112955837393637565509755521, 1)]) 2 915 [(2220456443369572795003722034387960244297474489954286930127168653194753054528304594819826645449184358837725262367419551960421240178121519708997024025642479364740644309509654040112955837393637565509755521, 1)] ⟨c244, trivial⟩ (by decide +kernel)


-- The primes p_0 ⋯ p_(n-1) + c

set_option maxHeartbeats 0 in
theorem top106 : (Qf 106 + Wc.getD 106 0).Prime := by
  rw [Qf_eq 106 (by norm_num), show Ql P 106 1 + Wc.getD 106 0 = 151521411679651275011132543953376311964004066972606689153427336881854992567724460294429083492800459737673130059467002646903931073695536639941219637506214383793800345244043516019092325035883377583122456232162242090392205219246549175072397 by decide +kernel]
  exact c11

set_option maxHeartbeats 0 in
theorem top107 : (Qf 107 + Wc.getD 107 0).Prime := by
  rw [Qf_eq 107 (by norm_num), show Ql P 107 1 + Wc.getD 107 0 = 88943068655955298431534803300631895122870387312920126533061846749648880637254258192829872010273869866014127344907130553732607540259280007645495927216147843286960802658253543903207194796063542641292881808279236107060224463697724255033528991 by decide +kernel]
  exact c27

set_option maxHeartbeats 0 in
theorem top108 : (Qf 108 + Wc.getD 108 0).Prime := by
  rw [Qf_eq 108 (by norm_num), show Ql P 108 1 + Wc.getD 108 0 = 52743239712981491969900138357274713807862139676561635034105675122541786217891775108348114102092404830546377515529928418363436271373753044533779084839175671069167755976344351534601866514065680786286678912309587011486713106972750483150440878733 by decide +kernel]
  exact c41

set_option maxHeartbeats 0 in
theorem top109 : (Qf 109 + Wc.getD 109 0).Prime := by
  rw [Qf_eq 109 (by norm_num), show Ql P 109 1 + Wc.getD 109 0 = 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407005072938259 by decide +kernel]
  exact c60

set_option maxHeartbeats 0 in
theorem top110 : (Qf 110 + Wc.getD 110 0).Prime := by
  rw [Qf_eq 110 (by norm_num), show Ql P 110 1 + Wc.getD 110 0 = 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942374889347 by decide +kernel]
  exact c79

set_option maxHeartbeats 0 in
theorem top111 : (Qf 111 + Wc.getD 111 0).Prime := by
  rw [Qf_eq 111 (by norm_num), show Ql P 111 1 + Wc.getD 111 0 = 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234987088680409 by decide +kernel]
  exact c99

set_option maxHeartbeats 0 in
theorem top112 : (Qf 112 + Wc.getD 112 0).Prime := by
  rw [Qf_eq 112 (by norm_num), show Ql P 112 1 + Wc.getD 112 0 = 7065082905610670635289631885226432496067707827949523931435807838913048457520789055494037084412075040424013773375020643195621854365257560142558528026088280370852548018338331604524048659167563677388841341341023994462256232904608485411610607046976153092481 by decide +kernel]
  exact c119

set_option maxHeartbeats 0 in
theorem top113 : (Qf 113 + Wc.getD 113 0).Prime := by
  rw [Qf_eq 113 (by norm_num), show Ql P 113 1 + Wc.getD 113 0 = 4359156152761783781973702873184708850073775729844856265695893436609350898290326847239820881082250299941616498172387736851698684143363914607958611792096468988816022127314750599991338022706386788948915107607411804583212095702143435498963744547984228253391707 by decide +kernel]
  exact c137

set_option maxHeartbeats 0 in
theorem top114 : (Qf 114 + Wc.getD 114 0).Prime := by
  rw [Qf_eq 114 (by norm_num), show Ql P 114 1 + Wc.getD 114 0 = 2698317658559544161041722078501334778195667176773966028465758037261188206041712318441449125389912935663860612368708009111201485484742263142326380699307714304077117696807830621394638236055253422359378451608987907037008287239626786573858557875202237146964681387 by decide +kernel]
  exact c154

set_option maxHeartbeats 0 in
theorem top115 : (Qf 115 + Wc.getD 115 0).Prime := by
  rw [Qf_eq 115 (by norm_num), show Ql P 115 1 + Wc.getD 115 0 = 1702638442551072365617326631534342245041465988544372563961893321511809758012320472936554398121035062403896046404654753749168137340872368042807946221263167725872661266685741122100016726950864909508767802965271369340352229248204502328104750019252611639587487114691 by decide +kernel]
  exact c170

set_option maxHeartbeats 0 in
theorem top116 : (Qf 116 + Wc.getD 116 0).Prime := by
  rw [Qf_eq 116 (by norm_num), show Ql P 116 1 + Wc.getD 116 0 = 1091391241675237386360706370813513379071579698656942813499573619089070054885897423152331369195583475000897365745383697153216776035499187915439893527829690512284375871945560059266110721975504406995120161700738947747165778948099085992315144762340924060975411563932179 by decide +kernel]
  exact c184

set_option maxHeartbeats 0 in
theorem top117 : (Qf 117 + Wc.getD 117 0).Prime := by
  rw [Qf_eq 117 (by norm_num), show Ql P 117 1 + Wc.getD 117 0 = 701764568397177639429934196433089102743025746236414229080225837074272045291632043086949070392760174425577006174281717269518386990825977829627851538394490999398853685660995118108109194230249333697862263973575143401427595863627712293058638082185214171207189543306848647 by decide +kernel]
  exact c202

set_option maxHeartbeats 0 in
theorem top118 : (Qf 118 + Wc.getD 118 0).Prime := by
  rw [Qf_eq 118 (by norm_num), show Ql P 118 1 + Wc.getD 118 0 = 454041675752973932711167425092208649474737657814960006214906116587054013303685931877256048544115832853348322994760271073378396383064407655769219945341235676611058334622663841415946648666971318902516884790903117780723654523767129853608938839173833568771051634391510501293 by decide +kernel]
  exact c214

set_option maxHeartbeats 0 in
theorem top119 : (Qf 119 + Wc.getD 119 0).Prime := by
  rw [Qf_eq 119 (by norm_num), show Ql P 119 1 + Wc.getD 119 0 = 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481305809113 by decide +kernel]
  exact c232

set_option maxHeartbeats 0 in
theorem top120 : (Qf 120 + Wc.getD 120 0).Prime := by
  rw [Qf_eq 120 (by norm_num), show Ql P 120 1 + Wc.getD 120 0 = 195386392201750013541798544537654871502515432074538294594441904432557192382935256006943963601843734004282823789366203170193705180334957353284201111418857925009006899963167062885000073480911766749363383481414965965225468080249137688513973823845158278148540336672680024607580523 by decide +kernel]
  exact c245


set_option maxRecDepth 10000 in
theorem top (n : ℕ) (h1 : 106 ≤ n) (h2 : n ≤ 120) : (Qf n + Wc.getD n 0).Prime := by
  interval_cases n <;> first
    | exact top106
    | exact top107
    | exact top108
    | exact top109
    | exact top110
    | exact top111
    | exact top112
    | exact top113
    | exact top114
    | exact top115
    | exact top116
    | exact top117
    | exact top118
    | exact top119
    | exact top120

end PfA38771H3

theorem OMA.solution : OMA.R_OeisA38771_conjecture2_R1_H1_R1.H3 := by
  intro n h1 h2
  have hw := PfA38771H3.wB_ok
  simp only [PfA38771H3.wB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range] at hw
  obtain ⟨⟨⟨⟨h1', h2'⟩, h3⟩, h4⟩, h5⟩ := hw n (by omega)
  refine ⟨PfA38771H3.Wc.getD n 0, h1',
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h4) h2' h3, ?_, ?_⟩
  · rw [PfA38771H3.prod_nth n h2]
    exact PfA38771H3.top n h1 h2
  · rw [PfA38771H3.nth_P n (by omega)]
    exact h5
