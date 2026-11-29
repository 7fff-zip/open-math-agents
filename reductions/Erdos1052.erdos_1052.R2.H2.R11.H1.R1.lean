import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R11.H1.R1

Step `H1` of `Erdos1052.erdos_1052.R2.H2.R11` isolates the exact odd powerful core `c = 3^13`
(`F = {3, 5, 7, 13, 17, 19, 103, 617, 398581}` excluded from the residual support `P`, with
`(2^a + 1) * 2^15 * ∏_{p ∈ P} (p + 1) = 2^(a + 1) * 19683 * ∏_{p ∈ P} p`) and restricts `a`
to three branches:
1. `a.Prime ∧ 269 ≤ a`,
2. `a % 16 = 8 ∧ ((a / 8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a / 8 = r ^ 2)`,
3. `a = 2 ^ a.factorization 2 ∧ 20 ≤ a.factorization 2`.

We prove four unconditional structural refinements across all three branches and split the
bounded-height (`v_2(a) ∈ {0, 3}`) and Fermat (`a = 2^h`) regimes cleanly into `H1` and `H2`:
1. **Universal `(257, 43, 11) ⊆ P` chain at `a % 16 = 8`**: since `a / 8` is odd,
   `257 = 2^8 + 1 ∣ 2^a + 1` forces `257 ∈ P`, hence `43 ∈ P` (`43 ∣ 258`) and `11 ∈ P` (`11 ∣ 44`),
   so by unique-supplier (`11^2 ∤ LHS`) no prime `q ∈ P \ {43}` can satisfy `11 ∣ q + 1`.
2. **Simultaneous prime and prime-square exclusions at `a % 16 = 8`**: 19 odd prime
   divisors `r ∈ {3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131}` of `a / 8` are unconditionally refuted via `2^(8r) + 1 ∣ 2^a + 1`
   (including `r = 5` via `4278255361 → 2139127681 → 101 → 17` and `11`-supplier collisions
   against `43` at `r ∈ {19, 103, 107}`). Because `r ∣ r^2`, this eliminates every prime `< 17`
   (leaving only `13` below `23`, so `a / 8 ∈ {13} ∪ [23, ∞)` when prime and `r ∈ {13} ∪ [23, ∞)`
   when `a / 8 = r^2`).
3. **Odd prime exclusions `269 ≤ a < 600`**: 23 primes `a ∈ {271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587}` are
   eliminated via `powModFuel`-verified cyclotomic cascades into `F`.
4. **Higher Fermat height exclusions `h ≥ 20`**: 7 Fermat heights
   `h ∈ {21, 23, 30, 32, 36, 38, 39}` (up to `F_38 = 2^(2^38) + 1`) are eliminated via `iterSqMod` and Lucas
   primality certificates.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @jakubkrcmar, @ubuwaits,
@adammcarter, and @npnelson's `3^13` core reduction in `Erdos1052.erdos_1052.R2.H2.R11`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

-- Section 1. Kernel modular arithmetic and Lucas primality certificates.

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | k + 1, b, e, p =>
    let half := powModFuel k ((b * b) % p) (e / 2) p
    if e % 2 = 1 then (b * half) % p else half

private theorem powModFuel_zmod (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k →
    ((powModFuel k b e p : ℕ) : ZMod p) = (b : ZMod p) ^ e
  | 0, b, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModFuel]
  | k + 1, b, e, he => by
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := powModFuel_zmod p k ((b * b) % p) (e / 2) he2
    have hbb : (((b * b) % p : ℕ) : ZMod p) = (b : ZMod p) ^ 2 := by simp [sq]
    rw [hbb, ← pow_mul] at ih
    dsimp [powModFuel]
    split_ifs with hodd
    · simp only [ZMod.natCast_mod, Nat.cast_mul, ih]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, mul_comm]
    · rw [ih]
      congr 1
      omega

private theorem pow_mod_eq_one {p g k : ℕ} (hlt : p - 1 < 2 ^ k)
    (hmod : powModFuel k g (p - 1) p = 1 % p) : (g : ZMod p) ^ (p - 1) = 1 := by
  have hz := powModFuel_zmod p k g (p - 1) hlt
  rw [hmod] at hz
  simpa using hz.symm

private theorem pow_mod_ne_one {p g e k : ℕ} (hlt : e < 2 ^ k)
    (hmod : powModFuel k g e p % p ≠ 1 % p) : (g : ZMod p) ^ e ≠ 1 := by
  intro heq
  apply hmod
  have hz := (powModFuel_zmod p k g e hlt).trans heq
  have hz' : ((powModFuel k g e p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hz
  exact (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hz'

private theorem seed_dvd_of_powModFuel {p d k : ℕ} (hlt : d < 2 ^ k)
    (hchk : (powModFuel k 2 d p + 1) % p = 0) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mp
  have hz := (powModFuel_zmod p k 2 d hlt).symm
  have h0 : ((powModFuel k 2 d p + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hchk)
  push_cast at hz h0 ⊢
  rwa [hz]

private def iterSqMod (p : ℕ) : ℕ → ℕ
  | 0 => 2 % p
  | k + 1 => (iterSqMod p k * iterSqMod p k) % p

private theorem two_pow_two_pow_mod (p : ℕ) : ∀ k : ℕ, (2 ^ (2 ^ k)) % p = iterSqMod p k % p
  | 0 => by simp [iterSqMod]
  | k + 1 => by
    have ih := two_pow_two_pow_mod p k
    have hexp : 2 ^ (2 ^ (k + 1)) = (2 ^ (2 ^ k)) * (2 ^ (2 ^ k)) := by
      rw [pow_succ, pow_mul, sq]
    rw [hexp, Nat.mul_mod, ih, ← Nat.mul_mod]
    simp [iterSqMod]

private theorem fermat_dvd_of_iterSqMod {p h : ℕ} (hchk : (iterSqMod p h + 1) % p = 0) :
    p ∣ 2 ^ (2 ^ h) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_two_pow_mod p h]
  simpa [Nat.add_mod] using hchk

private theorem pr_501203 : Nat.Prime 501203 := by
  refine lucas_primality 501203 ((5 : ℕ) : ZMod 501203) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 501203) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 501203 - 1 = ([2 ^ 1, 13 ^ 1, 37 ^ 1, 521 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 501203) (g := 5) (e := (501203 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 501203) (g := 5) (e := (501203 - 1) / 13) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 501203) (g := 5) (e := (501203 - 1) / 37) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 501203) (g := 5) (e := (501203 - 1) / 521) (k := 55) (by decide) (by decide +kernel)
private theorem pr_662003 : Nat.Prime 662003 := by
  refine lucas_primality 662003 ((2 : ℕ) : ZMod 662003) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 662003) (g := 2) (k := 55) (by decide) (by decide +kernel)
  · have e : 662003 - 1 = ([2 ^ 1, 11 ^ 1, 30091 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 662003) (g := 2) (e := (662003 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 662003) (g := 2) (e := (662003 - 1) / 11) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 662003) (g := 2) (e := (662003 - 1) / 30091) (k := 55) (by decide) (by decide +kernel)
private theorem pr_744721 : Nat.Prime 744721 := by
  refine lucas_primality 744721 ((33 : ℕ) : ZMod 744721) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 744721) (g := 33) (k := 55) (by decide) (by decide +kernel)
  · have e : 744721 - 1 = ([2 ^ 4, 3 ^ 1, 5 ^ 1, 29 ^ 1, 107 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 744721) (g := 33) (e := (744721 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 744721) (g := 33) (e := (744721 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 744721) (g := 33) (e := (744721 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 744721) (g := 33) (e := (744721 - 1) / 29) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 744721) (g := 33) (e := (744721 - 1) / 107) (k := 55) (by decide) (by decide +kernel)
private theorem pr_782209 : Nat.Prime 782209 := by
  refine lucas_primality 782209 ((17 : ℕ) : ZMod 782209) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 782209) (g := 17) (k := 55) (by decide) (by decide +kernel)
  · have e : 782209 - 1 = ([2 ^ 7, 3 ^ 2, 7 ^ 1, 97 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 782209) (g := 17) (e := (782209 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 782209) (g := 17) (e := (782209 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 782209) (g := 17) (e := (782209 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 782209) (g := 17) (e := (782209 - 1) / 97) (k := 55) (by decide) (by decide +kernel)
private theorem pr_1012463 : Nat.Prime 1012463 := by
  refine lucas_primality 1012463 ((5 : ℕ) : ZMod 1012463) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 1012463) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 1012463 - 1 = ([2 ^ 1, 11 ^ 1, 46021 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1012463) (g := 5) (e := (1012463 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1012463) (g := 5) (e := (1012463 - 1) / 11) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1012463) (g := 5) (e := (1012463 - 1) / 46021) (k := 55) (by decide) (by decide +kernel)
private theorem pr_1211489 : Nat.Prime 1211489 := by
  refine lucas_primality 1211489 ((3 : ℕ) : ZMod 1211489) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 1211489) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 1211489 - 1 = ([2 ^ 5, 17 ^ 2, 131 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1211489) (g := 3) (e := (1211489 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1211489) (g := 3) (e := (1211489 - 1) / 17) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1211489) (g := 3) (e := (1211489 - 1) / 131) (k := 55) (by decide) (by decide +kernel)
private theorem pr_1489441 : Nat.Prime 1489441 := by
  refine lucas_primality 1489441 ((11 : ℕ) : ZMod 1489441) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 1489441) (g := 11) (k := 55) (by decide) (by decide +kernel)
  · have e : 1489441 - 1 = ([2 ^ 5, 3 ^ 1, 5 ^ 1, 29 ^ 1, 107 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1489441) (g := 11) (e := (1489441 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1489441) (g := 11) (e := (1489441 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1489441) (g := 11) (e := (1489441 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1489441) (g := 11) (e := (1489441 - 1) / 29) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1489441) (g := 11) (e := (1489441 - 1) / 107) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2769467 : Nat.Prime 2769467 := by
  refine lucas_primality 2769467 ((5 : ℕ) : ZMod 2769467) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2769467) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 2769467 - 1 = ([2 ^ 1, 7 ^ 1, 337 ^ 1, 587 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2769467) (g := 5) (e := (2769467 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2769467) (g := 5) (e := (2769467 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2769467) (g := 5) (e := (2769467 - 1) / 337) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2769467) (g := 5) (e := (2769467 - 1) / 587) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2837017 : Nat.Prime 2837017 := by
  refine lucas_primality 2837017 ((15 : ℕ) : ZMod 2837017) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2837017) (g := 15) (k := 55) (by decide) (by decide +kernel)
  · have e : 2837017 - 1 = ([2 ^ 3, 3 ^ 2, 7 ^ 1, 13 ^ 1, 433 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2837017) (g := 15) (e := (2837017 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2837017) (g := 15) (e := (2837017 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2837017) (g := 15) (e := (2837017 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2837017) (g := 15) (e := (2837017 - 1) / 13) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2837017) (g := 15) (e := (2837017 - 1) / 433) (k := 55) (by decide) (by decide +kernel)
private theorem pr_3308801 : Nat.Prime 3308801 := by
  refine lucas_primality 3308801 ((3 : ℕ) : ZMod 3308801) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 3308801) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 3308801 - 1 = ([2 ^ 8, 5 ^ 2, 11 ^ 1, 47 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3308801) (g := 3) (e := (3308801 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3308801) (g := 3) (e := (3308801 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3308801) (g := 3) (e := (3308801 - 1) / 11) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3308801) (g := 3) (e := (3308801 - 1) / 47) (k := 55) (by decide) (by decide +kernel)
private theorem pr_3495253 : Nat.Prime 3495253 := by
  refine lucas_primality 3495253 ((2 : ℕ) : ZMod 3495253) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 3495253) (g := 2) (k := 55) (by decide) (by decide +kernel)
  · have e : 3495253 - 1 = ([2 ^ 2, 3 ^ 1, 291271 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3495253) (g := 2) (e := (3495253 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3495253) (g := 2) (e := (3495253 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3495253) (g := 2) (e := (3495253 - 1) / 291271) (k := 55) (by decide) (by decide +kernel)
private theorem pr_3740281 : Nat.Prime 3740281 := by
  refine lucas_primality 3740281 ((21 : ℕ) : ZMod 3740281) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 3740281) (g := 21) (k := 55) (by decide) (by decide +kernel)
  · have e : 3740281 - 1 = ([2 ^ 3, 3 ^ 1, 5 ^ 1, 71 ^ 1, 439 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3740281) (g := 21) (e := (3740281 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3740281) (g := 21) (e := (3740281 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3740281) (g := 21) (e := (3740281 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3740281) (g := 21) (e := (3740281 - 1) / 71) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3740281) (g := 21) (e := (3740281 - 1) / 439) (k := 55) (by decide) (by decide +kernel)
private theorem pr_3972019 : Nat.Prime 3972019 := by
  refine lucas_primality 3972019 ((2 : ℕ) : ZMod 3972019) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 3972019) (g := 2) (k := 55) (by decide) (by decide +kernel)
  · have e : 3972019 - 1 = ([2 ^ 1, 3 ^ 1, 662003 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3972019) (g := 2) (e := (3972019 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3972019) (g := 2) (e := (3972019 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq pr_662003).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 3972019) (g := 2) (e := (3972019 - 1) / 662003) (k := 55) (by decide) (by decide +kernel)
private theorem pr_10589741 : Nat.Prime 10589741 := by
  refine lucas_primality 10589741 ((2 : ℕ) : ZMod 10589741) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 10589741) (g := 2) (k := 55) (by decide) (by decide +kernel)
  · have e : 10589741 - 1 = ([2 ^ 2, 5 ^ 1, 7 ^ 1, 75641 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 10589741) (g := 2) (e := (10589741 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 10589741) (g := 2) (e := (10589741 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 10589741) (g := 2) (e := (10589741 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 10589741) (g := 2) (e := (10589741 - 1) / 75641) (k := 55) (by decide) (by decide +kernel)
private theorem pr_13981013 : Nat.Prime 13981013 := by
  refine lucas_primality 13981013 ((2 : ℕ) : ZMod 13981013) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 13981013) (g := 2) (k := 55) (by decide) (by decide +kernel)
  · have e : 13981013 - 1 = ([2 ^ 2, 3495253 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 13981013) (g := 2) (e := (13981013 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq pr_3495253).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 13981013) (g := 2) (e := (13981013 - 1) / 3495253) (k := 55) (by decide) (by decide +kernel)
private theorem pr_27962027 : Nat.Prime 27962027 := by
  refine lucas_primality 27962027 ((2 : ℕ) : ZMod 27962027) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 27962027) (g := 2) (k := 55) (by decide) (by decide +kernel)
  · have e : 27962027 - 1 = ([2 ^ 1, 13981013 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 27962027) (g := 2) (e := (27962027 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq pr_13981013).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 27962027) (g := 2) (e := (27962027 - 1) / 13981013) (k := 55) (by decide) (by decide +kernel)
private theorem pr_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 ((3 : ℕ) : ZMod 167772161) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 167772161) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 167772161 - 1 = ([2 ^ 25, 5 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 167772161) (g := 3) (e := (167772161 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 167772161) (g := 3) (e := (167772161 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2139127681 : Nat.Prime 2139127681 := by
  refine lucas_primality 2139127681 ((14 : ℕ) : ZMod 2139127681) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2139127681) (g := 14) (k := 55) (by decide) (by decide +kernel)
  · have e : 2139127681 - 1 = ([2 ^ 7, 3 ^ 1, 5 ^ 1, 17 ^ 1, 65537 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2139127681) (g := 14) (e := (2139127681 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2139127681) (g := 14) (e := (2139127681 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2139127681) (g := 14) (e := (2139127681 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2139127681) (g := 14) (e := (2139127681 - 1) / 17) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2139127681) (g := 14) (e := (2139127681 - 1) / 65537) (k := 55) (by decide) (by decide +kernel)
private theorem pr_4278255361 : Nat.Prime 4278255361 := by
  refine lucas_primality 4278255361 ((23 : ℕ) : ZMod 4278255361) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 4278255361) (g := 23) (k := 55) (by decide) (by decide +kernel)
  · have e : 4278255361 - 1 = ([2 ^ 8, 3 ^ 1, 5 ^ 1, 17 ^ 1, 65537 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4278255361) (g := 23) (e := (4278255361 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4278255361) (g := 23) (e := (4278255361 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4278255361) (g := 23) (e := (4278255361 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4278255361) (g := 23) (e := (4278255361 - 1) / 17) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4278255361) (g := 23) (e := (4278255361 - 1) / 65537) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 ((3 : ℕ) : ZMod 2748779069441) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2748779069441) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 2748779069441 - 1 = ([2 ^ 39, 5 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2748779069441) (g := 3) (e := (2748779069441 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2748779069441) (g := 3) (e := (2748779069441 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
private theorem pr_4485296422913 : Nat.Prime 4485296422913 := by
  refine lucas_primality 4485296422913 ((3 : ℕ) : ZMod 4485296422913) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 4485296422913) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 4485296422913 - 1 = ([2 ^ 23, 503 ^ 1, 1063 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4485296422913) (g := 3) (e := (4485296422913 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4485296422913) (g := 3) (e := (4485296422913 - 1) / 503) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4485296422913) (g := 3) (e := (4485296422913 - 1) / 1063) (k := 55) (by decide) (by decide +kernel)
private theorem pr_12704513261569 : Nat.Prime 12704513261569 := by
  refine lucas_primality 12704513261569 ((11 : ℕ) : ZMod 12704513261569) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 12704513261569) (g := 11) (k := 55) (by decide) (by decide +kernel)
  · have e : 12704513261569 - 1 = ([2 ^ 33, 3 ^ 1, 17 ^ 1, 29 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 17) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 12704513261569) (g := 11) (e := (12704513261569 - 1) / 29) (k := 55) (by decide) (by decide +kernel)
private theorem pr_25409026523137 : Nat.Prime 25409026523137 := by
  refine lucas_primality 25409026523137 ((5 : ℕ) : ZMod 25409026523137) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 25409026523137) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 25409026523137 - 1 = ([2 ^ 34, 3 ^ 1, 17 ^ 1, 29 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 17) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25409026523137) (g := 5) (e := (25409026523137 - 1) / 29) (k := 55) (by decide) (by decide +kernel)
private theorem pr_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 ((11 : ℕ) : ZMod 46179488366593) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 46179488366593) (g := 11) (k := 55) (by decide) (by decide +kernel)
  · have e : 46179488366593 - 1 = ([2 ^ 41, 3 ^ 1, 7 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 46179488366593) (g := 11) (e := (46179488366593 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 46179488366593) (g := 11) (e := (46179488366593 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 46179488366593) (g := 11) (e := (46179488366593 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
private theorem pr_640126220763137 : Nat.Prime 640126220763137 := by
  refine lucas_primality 640126220763137 ((3 : ℕ) : ZMod 640126220763137) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 640126220763137) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 640126220763137 - 1 = ([2 ^ 32, 103 ^ 1, 1447 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 640126220763137) (g := 3) (e := (640126220763137 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 640126220763137) (g := 3) (e := (640126220763137 - 1) / 103) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 640126220763137) (g := 3) (e := (640126220763137 - 1) / 1447) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2917004348489729 : Nat.Prime 2917004348489729 := by
  refine lucas_primality 2917004348489729 ((3 : ℕ) : ZMod 2917004348489729) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2917004348489729) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 2917004348489729 - 1 = ([2 ^ 40, 7 ^ 1, 379 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2917004348489729) (g := 3) (e := (2917004348489729 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2917004348489729) (g := 3) (e := (2917004348489729 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2917004348489729) (g := 3) (e := (2917004348489729 - 1) / 379) (k := 55) (by decide) (by decide +kernel)

-- Section 2. Residual support forcing, unique supplier, and forced {257, 43, 11} chain.

private theorem not_dvd_19683 {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) : ¬ r ∣ 19683 := by
  intro hd
  have hpow : r ∣ 3 ^ 9 := by simpa using hd
  exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow hpow))

private theorem force_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1))) : r ∈ P := by
  rw [hnat] at hd
  rcases hr.dvd_mul.mp hd with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))).elim
    · exact (not_dvd_19683 hr hr3 hc).elim
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hpP q hq).1).mp hrq]

private theorem no_sq_lhs {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r * r ∣ (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1))) : False := by
  have hrP : r ∈ P := force_in_P hpP hnat hr hr2 hr3 ((dvd_mul_right r r).trans hd)
  rw [hnat, ← Finset.mul_prod_erase P (fun q => q) hrP, mul_left_comm] at hd
  have h1 : r ∣ 2 ^ (a + 1) * 19683 * ∏ q ∈ P.erase r, q :=
    Nat.dvd_of_mul_dvd_mul_left hr.pos hd
  rcases hr.dvd_mul.mp h1 with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
    · exact not_dvd_19683 hr hr3 hc
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hpP q (Finset.mem_of_mem_erase hq)).1).mp hrq
    exact (Finset.ne_of_mem_erase hq) heq.symm

private theorem seed_dvd_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ 2 ^ a + 1) : r ∈ P :=
  force_in_P hpP hnat hr hr2 hr3 ((hd.mul_right _).mul_right _)

private theorem shift_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ q + 1) :
    r ∈ P :=
  force_in_P hpP hnat hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem unique_supplier {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q))
    {q₁ q₂ r : ℕ} (hq₁ : q₁ ∈ P) (hq₂ : q₂ ∈ P)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd₁ : r ∣ q₁ + 1) (hd₂ : r ∣ q₂ + 1) : q₁ = q₂ := by
  by_contra hne
  apply no_sq_lhs hpP hnat hr hr2 hr3
  have hsub : ({q₁, q₂} : Finset ℕ) ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq₁
    · rwa [Finset.mem_singleton.mp hx]
  have hprod : (q₁ + 1) * (q₂ + 1) ∣ ∏ x ∈ P, (x + 1) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
    rwa [Finset.prod_pair hne] at h
  exact ((mul_dvd_mul hd₁ hd₂).trans hprod).mul_left _

private theorem two_pow_eight_r_dvd {a r : ℕ} (hm16 : a % 16 = 8) (hr_dvd : r ∣ a / 8) :
    2 ^ (8 * r) + 1 ∣ 2 ^ a + 1 := by
  have hb_odd : Odd (a / 8) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := hr_dvd
  have hk_odd : Odd k := by
    rw [hk] at hb_odd
    exact Odd.of_dvd_nat hb_odd ⟨r, mul_comm r k⟩
  have ha_eq : a = (8 * r) * k := by
    have h8 : a = 8 * (a / 8) := by omega
    calc a = 8 * (a / 8) := h8
      _ = 8 * (r * k) := by rw [hk]
      _ = (8 * r) * k := by ring
  rw [ha_eq, pow_mul 2 (8 * r) k]
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ (8 * r)) 1 (n := k) hk_odd
  rwa [one_pow] at hd

private theorem forced_43_of_mod16_8 {a : ℕ} {P : Finset ℕ}
    (hm16 : a % 16 = 8)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    43 ∈ P := by
  have hd257 : 257 ∣ 2 ^ a + 1 := by
    have h := two_pow_eight_r_dvd (r := 1) hm16 (one_dvd _)
    simpa using h
  have h257P : 257 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) hd257
  exact shift_in_P hpP hnat h257P (by norm_num) (by decide) (by decide) (by decide)

-- Section 3. Exclusions on all three branches at c = 3^13.

private theorem branch1_refine {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    a ∉ ({271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587} : Finset ℕ) := by
  intro ha_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
  rcases ha_in with ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case
  · subst a
    have c0 : 1627 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 1627) (d := 271) (k := 12) (by decide) (by decide +kernel))
    have c1 : 37 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c2 (by decide)
  · subst a
    have c0 : 1699 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 1699) (d := 283) (k := 12) (by decide) (by decide +kernel))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst a
    have c0 : 587 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 587) (d := 293) (k := 12) (by decide) (by decide +kernel))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst a
    have c0 : 64067 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 64067) (d := 311) (k := 12) (by decide) (by decide +kernel))
    have c1 : 19 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c1 (by decide)
  · subst a
    have c0 : 5297 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 5297) (d := 331) (k := 12) (by decide) (by decide +kernel))
    have c1 : 883 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 13 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 13 c2 (by decide)
  · subst a
    have c0 : 21569 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 21569) (d := 337) (k := 12) (by decide) (by decide +kernel))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst a
    have c0 : 2203 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 2203) (d := 367) (k := 12) (by decide) (by decide +kernel))
    have c1 : 19 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c1 (by decide)
  · subst a
    have c0 : 60427 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 60427) (d := 373) (k := 12) (by decide) (by decide +kernel))
    have c1 : 15107 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 1259 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c3 (by decide)
  · subst a
    have c0 : 13499 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 13499) (d := 397) (k := 12) (by decide) (by decide +kernel))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst a
    have c0 : 5867 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 5867) (d := 419) (k := 12) (by decide) (by decide +kernel))
    have c1 : 163 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 41 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c3 : 7 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c3 (by decide)
  · subst a
    have c0 : 4211 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 4211) (d := 421) (k := 12) (by decide) (by decide +kernel))
    have c1 : 13 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 13 c1 (by decide)
  · subst a
    have c0 : 2837017 ∈ P := seed_dvd_in_P hpP hnat pr_2837017 (by decide) (by decide) (seed_dvd_of_powModFuel (p := 2837017) (d := 433) (k := 12) (by decide) (by decide +kernel))
    have c1 : 19979 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c2 (by decide)
  · subst a
    have c0 : 3740281 ∈ P := seed_dvd_in_P hpP hnat pr_3740281 (by decide) (by decide) (seed_dvd_of_powModFuel (p := 3740281) (d := 439) (k := 12) (by decide) (by decide +kernel))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst a
    have c0 : 194867 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 194867) (d := 449) (k := 12) (by decide) (by decide +kernel))
    have c1 : 5413 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 2707 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c3 : 677 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c4 : 113 ∈ P := shift_in_P hpP hnat c3 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c5 : 19 ∈ P := shift_in_P hpP hnat c4 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c5 (by decide)
  · subst a
    have c0 : 99577 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 99577) (d := 461) (k := 12) (by decide) (by decide +kernel))
    have c1 : 49789 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c2 (by decide)
  · subst a
    have c0 : 38321 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 38321) (d := 479) (k := 12) (by decide) (by decide +kernel))
    have c1 : 2129 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c2 (by decide)
  · subst a
    have c0 : 163673 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 163673) (d := 499) (k := 12) (by decide) (by decide +kernel))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst a
    have c0 : 1019 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 1019) (d := 509) (k := 12) (by decide) (by decide +kernel))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst a
    have c0 : 86561 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 86561) (d := 541) (k := 12) (by decide) (by decide +kernel))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst a
    have c0 : 124769 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 124769) (d := 557) (k := 12) (by decide) (by decide +kernel))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst a
    have c0 : 10243 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 10243) (d := 569) (k := 12) (by decide) (by decide +kernel))
    have c1 : 13 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 13 c1 (by decide)
  · subst a
    have c0 : 75011 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) (seed_dvd_of_powModFuel (p := 75011) (d := 577) (k := 12) (by decide) (by decide +kernel))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst a
    have c0 : 2769467 ∈ P := seed_dvd_in_P hpP hnat pr_2769467 (by decide) (by decide) (seed_dvd_of_powModFuel (p := 2769467) (d := 587) (k := 12) (by decide) (by decide +kernel))
    have c1 : 13 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 13 c1 (by decide)

private theorem branch2_refine {a : ℕ} {P : Finset ℕ}
    (hm16 : a % 16 = 8)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    ∀ r ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131} : Finset ℕ), ¬ r ∣ a / 8 := by
  have h43P : 43 ∈ P := forced_43_of_mod16_8 hm16 hpP hnat
  intro r hr_in hr_dvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
  rcases hr_in with hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case | hr_case
  · subst r
    have c0 : 97 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 97) (d := 8 * 3) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 3) hm16 hr_dvd))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst r
    have c0 : 4278255361 ∈ P := seed_dvd_in_P hpP hnat pr_4278255361 (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 4278255361) (d := 8 * 5) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 5) hm16 hr_dvd))
    have c1 : 2139127681 ∈ P := shift_in_P hpP hnat c0 pr_2139127681 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 101 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c3 : 17 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 17 c3 (by decide)
  · subst r
    have c0 : 5153 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 5153) (d := 8 * 7) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 7) hm16 hr_dvd))
    have c1 : 859 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c2 (by decide)
  · subst r
    have c0 : 229153 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 229153) (d := 8 * 11) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 11) hm16 hr_dvd))
    have c1 : 114577 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 59 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c3 (by decide)
  · subst r
    have c0 : 383521 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 383521) (d := 8 * 17) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 17) hm16 hr_dvd))
    have c1 : 113 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c2 (by decide)
  · subst r
    have c0 : 27361 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 27361) (d := 8 * 19) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 19) hm16 hr_dvd))
    have c1 : 13681 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 6841 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have heq43 : 6841 = 43 := unique_supplier hpP hnat c2 h43P (by norm_num : Nat.Prime 11) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide)
    omega
  · subst r
    have c0 : 929 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 929) (d := 8 * 29) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 29) hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst r
    have c0 : 8929 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 8929) (d := 8 * 31) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 31) hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst r
    have c0 : 80513 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 80513) (d := 8 * 37) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 37) hm16 hr_dvd))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst r
    have c0 : 4129 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 4129) (d := 8 * 43) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 43) hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · subst r
    have c0 : 3308801 ∈ P := seed_dvd_in_P hpP hnat pr_3308801 (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 3308801) (d := 8 * 47) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 47) hm16 hr_dvd))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · subst r
    have c0 : 4289 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 4289) (d := 8 * 67) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 67) hm16 hr_dvd))
    have heq43 : 4289 = 43 := unique_supplier hpP hnat c0 h43P (by norm_num : Nat.Prime 11) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide)
    omega
  · subst r
    have c0 : 290497 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 290497) (d := 8 * 89) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 89) hm16 hr_dvd))
    have c1 : 13 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 13 c1 (by decide)
  · subst r
    have c0 : 782209 ∈ P := seed_dvd_in_P hpP hnat pr_782209 (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 782209) (d := 8 * 97) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 97) hm16 hr_dvd))
    have heq43 : 782209 = 43 := unique_supplier hpP hnat c0 h43P (by norm_num : Nat.Prime 11) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide)
    omega
  · subst r
    have c0 : 203617 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 203617) (d := 8 * 101) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 101) hm16 hr_dvd))
    have c1 : 1669 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c2 (by decide)
  · subst r
    have c0 : 19777 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 19777) (d := 8 * 103) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 103) hm16 hr_dvd))
    have heq43 : 19777 = 43 := unique_supplier hpP hnat c0 h43P (by norm_num : Nat.Prime 11) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide)
    omega
  · subst r
    have c0 : 1489441 ∈ P := seed_dvd_in_P hpP hnat pr_1489441 (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 1489441) (d := 8 * 107) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 107) hm16 hr_dvd))
    have c1 : 744721 ∈ P := shift_in_P hpP hnat c0 pr_744721 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have heq43 : 744721 = 43 := unique_supplier hpP hnat c1 h43P (by norm_num : Nat.Prime 11) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)) (by decide)
    omega
  · subst r
    have c0 : 3617 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 3617) (d := 8 * 113) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 113) hm16 hr_dvd))
    have c1 : 67 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 17 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 17 c2 (by decide)
  · subst r
    have c0 : 1211489 ∈ P := seed_dvd_in_P hpP hnat pr_1211489 (by decide) (by decide) ((seed_dvd_of_powModFuel (p := 1211489) (d := 8 * 131) (k := 12) (by decide) (by decide +kernel)).trans (two_pow_eight_r_dvd (r := 131) hm16 hr_dvd))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)

private theorem branch3_refine {a : ℕ} {P : Finset ℕ}
    (ha_eq : a = 2 ^ a.factorization 2)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 19683 * (∏ q ∈ P, q)) :
    a.factorization 2 ∉ ({21, 23, 30, 32, 36, 38, 39} : Finset ℕ) := by
  set h := a.factorization 2
  intro hh_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
  rcases hh_in with hh_case | hh_case | hh_case | hh_case | hh_case | hh_case | hh_case
  · have c0 : 4485296422913 ∈ P := seed_dvd_in_P hpP hnat pr_4485296422913 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact fermat_dvd_of_iterSqMod (p := 4485296422913) (h := 21) (by decide +kernel))
    have c1 : 10487 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c2 (by decide)
  · have c0 : 167772161 ∈ P := seed_dvd_in_P hpP hnat pr_167772161 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact fermat_dvd_of_iterSqMod (p := 167772161) (h := 23) (by decide +kernel))
    have c1 : 27962027 ∈ P := shift_in_P hpP hnat c0 pr_27962027 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 103 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 103 c2 (by decide)
  · have c0 : 640126220763137 ∈ P := seed_dvd_in_P hpP hnat pr_640126220763137 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact fermat_dvd_of_iterSqMod (p := 640126220763137) (h := 30) (by decide +kernel))
    have c1 : 37 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c2 (by decide)
  · have c0 : 25409026523137 ∈ P := seed_dvd_in_P hpP hnat pr_25409026523137 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact fermat_dvd_of_iterSqMod (p := 25409026523137) (h := 32) (by decide +kernel))
    have c1 : 12704513261569 ∈ P := shift_in_P hpP hnat c0 pr_12704513261569 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c2 (by decide)
  · have c0 : 2748779069441 ∈ P := seed_dvd_in_P hpP hnat pr_2748779069441 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact fermat_dvd_of_iterSqMod (p := 2748779069441) (h := 36) (by decide +kernel))
    have c1 : 7 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 7 c1 (by decide)
  · have c0 : 2917004348489729 ∈ P := seed_dvd_in_P hpP hnat pr_2917004348489729 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact fermat_dvd_of_iterSqMod (p := 2917004348489729) (h := 38) (by decide +kernel))
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · have c0 : 46179488366593 ∈ P := seed_dvd_in_P hpP hnat pr_46179488366593 (by decide) (by decide) (by rw [ha_eq, hh_case]; exact fermat_dvd_of_iterSqMod (p := 46179488366593) (h := 39) (by decide +kernel))
    have c1 : 1012463 ∈ P := shift_in_P hpP hnat c0 pr_1012463 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 79 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c3 (by decide)

-- Section 4. Sub-hypotheses and main reduction theorem.

/-- Surviving bounded-2-adic binary exponents (`v_2(a) ∈ {0, 3}`) at `c = 3^13`. -/
def H1 : Prop :=
  let c : ℕ := 3 ^ 13
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ((a.Prime ∧ 269 ≤ a ∧ a ∉ ({271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587} : Finset ℕ)) ∨
     (a % 16 = 8 ∧ ((a / 8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a / 8 = r ^ 2) ∧
      ∀ r ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131} : Finset ℕ), ¬ r ∣ a / 8)) ∧
    5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving pure-power-of-two Fermat binary exponents (`20 ≤ h`, `h ∉ {21, 23, 30, 32, 36, 38, 39}`) at `c = 3^13`. -/
def H2 : Prop :=
  let c : ℕ := 3 ^ 13
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a = 2 ^ a.factorization 2 ∧ 20 ≤ a.factorization 2 ∧
    a.factorization 2 ∉ ({21, 23, 30, 32, 36, 38, 39} : Finset ℕ) ∧
    5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro a ⟨hshape, ha5, S, hScard, hSsub, hpS, E⟩
  obtain ⟨P, _, hgood, hnat, _, _⟩ := Core1594323Seed.of_test (by omega : 0 < a) hpS E
  have hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hgood q hq).1, (hgood q hq).2.1⟩
  have hinel : ∀ q ∈ P, q ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ) :=
    fun q hq => (hgood q hq).2.2
  rcases hshape with ⟨ha_pr, ha269⟩ | ⟨hm16, hb_shape⟩ | ⟨ha_pow, hh20⟩
  · exact Or.inl ⟨Or.inl ⟨ha_pr, ha269, branch1_refine hpP hinel hnat⟩, ha5, S, hScard, hSsub, hpS, E⟩
  · exact Or.inl ⟨Or.inr ⟨hm16, hb_shape, branch2_refine hm16 hpP hinel hnat⟩, ha5, S, hScard, hSsub, hpS, E⟩
  · exact Or.inr ⟨ha_pow, hh20, branch3_refine ha_pow hpP hinel hnat, ha5, S, hScard, hSsub, hpS, E⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1
