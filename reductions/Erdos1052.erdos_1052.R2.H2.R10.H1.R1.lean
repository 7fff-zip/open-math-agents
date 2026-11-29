import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R1

Step `H1` of `Erdos1052.erdos_1052.R2.H2.R10` isolates the odd powerful core `c = 3^7 * 139^2`
(`F = {5, 19, 23, 137, 151, 547, 4831, 9661} ⊆ S`, residual prime set `P = S \ F` satisfying
`(2^a + 1) * 2^21 * ∏_{q ∈ P} (q + 1) = 2^(a + 1) * 1565001 * ∏_{q ∈ P} q`) and restricts
the binary exponent `a ≥ 5` to four shapes:
1. `Odd a ∧ a.Prime`,
2. `a.factorization 2 = 2`,
3. `a.factorization 2 = 3`,
4. `14 ≤ a.factorization 2 ∧ a = 2 ^ a.factorization 2`.

We unconditionally refine all four shapes simultaneously:
1. **Global 2-adic lower bound `20 ≤ a`**: `2^21` divides the left-hand side while `1565001 * ∏_{q ∈ P} q`
   is odd, forcing `21 ≤ a + 1`. Combined with cyclotomic and square-multiplicity cascades at
   `a ∈ {23, 29, 31, 37, 41, 43, 47, 59, 73, 83}`, every odd prime exponent satisfies
   `53 ≤ a` and `a ∉ {59, 73, 83}`.
2. **Ten infinite prime-divisor exclusions at `a.factorization 2 = 2`**: writing `a = (4 * p) * r`
   with `Odd r` whenever an odd prime `p ∣ a`, `2^(4p) + 1 ∣ 2^a + 1` eliminates every
   `p ∈ {3, 5, 7, 11, 13, 17, 19, 29, 31, 59}` (in particular eliminating `3 ∣ a` via
   `241 ∣ 2^12 + 1` and `11^2 ∣ 242`, and forcing `92 ≤ a`).
3. **Six infinite prime-divisor exclusions at `a.factorization 2 = 3`**: writing `a = (8 * p) * r`
   with `Odd r`, `2^(8p) + 1 ∣ 2^a + 1` eliminates every `p ∈ {3, 7, 11, 17, 29, 31}`
   (eliminating `3 ∣ a` via `97 ∣ 2^24 + 1` and `7^2 ∣ 98`, and forcing `40 ≤ a`). Together with
   (1)–(2) and `a = 2^h`, this proves globally that `3 ∤ a` for every solution at `c = 3^7 * 139^2`.
4. **Eight higher Fermat height exclusions `h ∈ {15, 16, 17, 18, 19, 21, 23, 30}`**: using
   kernel-verified iterated modular squaring (`iterSqMod`, handling `F_30 = 2^(2^30) + 1` in 30
   steps) and Lucas primality certificates up to `640126220763137`, every Fermat exponent at
   these heights forces a shift cascade colliding with `F`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @jakubkrcmar and @ubuwaits's
core-shape reduction in `Erdos1052.erdos_1052.R2.H2.R10` and Wilfrid Keller's Fermat factor tables.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

-- Section 1. Fast kernel modular exponentiation for Lucas primality and Fermat divisibility.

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
    have he2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    have ih := powModFuel_zmod p k ((b * b) % p) (e / 2) he2
    have hbb : (((b * b) % p : ℕ) : ZMod p) = (b : ZMod p) ^ 2 := by
      simp [sq]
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

private theorem pr_2796203 : Nat.Prime 2796203 := by
  refine lucas_primality 2796203 ((5 : ℕ) : ZMod 2796203) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2796203) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 2796203 - 1 = ([2 ^ 1, 23 ^ 1, 89 ^ 1, 683 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2796203) (g := 5) (e := (2796203 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2796203) (g := 5) (e := (2796203 - 1) / 23) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2796203) (g := 5) (e := (2796203 - 1) / 89) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2796203) (g := 5) (e := (2796203 - 1) / 683) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2821517 : Nat.Prime 2821517 := by
  refine lucas_primality 2821517 ((2 : ℕ) : ZMod 2821517) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2821517) (g := 2) (k := 55) (by decide) (by decide +kernel)
  · have e : 2821517 - 1 = ([2 ^ 2, 449 ^ 1, 1571 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2821517) (g := 2) (e := (2821517 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2821517) (g := 2) (e := (2821517 - 1) / 449) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2821517) (g := 2) (e := (2821517 - 1) / 1571) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2991673 : Nat.Prime 2991673 := by
  refine lucas_primality 2991673 ((7 : ℕ) : ZMod 2991673) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2991673) (g := 7) (k := 55) (by decide) (by decide +kernel)
  · have e : 2991673 - 1 = ([2 ^ 3, 3 ^ 2, 37 ^ 1, 1123 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2991673) (g := 7) (e := (2991673 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2991673) (g := 7) (e := (2991673 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2991673) (g := 7) (e := (2991673 - 1) / 37) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2991673) (g := 7) (e := (2991673 - 1) / 1123) (k := 55) (by decide) (by decide +kernel)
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
private theorem pr_13631489 : Nat.Prime 13631489 := by
  refine lucas_primality 13631489 ((15 : ℕ) : ZMod 13631489) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 13631489) (g := 15) (k := 55) (by decide) (by decide +kernel)
  · have e : 13631489 - 1 = ([2 ^ 20, 13 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 13631489) (g := 15) (e := (13631489 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 13631489) (g := 15) (e := (13631489 - 1) / 13) (k := 55) (by decide) (by decide +kernel)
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
private theorem pr_15790321 : Nat.Prime 15790321 := by
  refine lucas_primality 15790321 ((19 : ℕ) : ZMod 15790321) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 15790321) (g := 19) (k := 55) (by decide) (by decide +kernel)
  · have e : 15790321 - 1 = ([2 ^ 4, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 241 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 15790321) (g := 19) (e := (15790321 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 15790321) (g := 19) (e := (15790321 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 15790321) (g := 19) (e := (15790321 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 15790321) (g := 19) (e := (15790321 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 15790321) (g := 19) (e := (15790321 - 1) / 13) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 15790321) (g := 19) (e := (15790321 - 1) / 241) (k := 55) (by decide) (by decide +kernel)
private theorem pr_25781083 : Nat.Prime 25781083 := by
  refine lucas_primality 25781083 ((5 : ℕ) : ZMod 25781083) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 25781083) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 25781083 - 1 = ([2 ^ 1, 3 ^ 1, 37 ^ 1, 116131 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25781083) (g := 5) (e := (25781083 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25781083) (g := 5) (e := (25781083 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25781083) (g := 5) (e := (25781083 - 1) / 37) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 25781083) (g := 5) (e := (25781083 - 1) / 116131) (k := 55) (by decide) (by decide +kernel)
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
private theorem pr_715827883 : Nat.Prime 715827883 := by
  refine lucas_primality 715827883 ((5 : ℕ) : ZMod 715827883) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 715827883) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 715827883 - 1 = ([2 ^ 1, 3 ^ 1, 7 ^ 1, 11 ^ 1, 31 ^ 1, 151 ^ 1, 331 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 715827883) (g := 5) (e := (715827883 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 715827883) (g := 5) (e := (715827883 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 715827883) (g := 5) (e := (715827883 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 715827883) (g := 5) (e := (715827883 - 1) / 11) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 715827883) (g := 5) (e := (715827883 - 1) / 31) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 715827883) (g := 5) (e := (715827883 - 1) / 151) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 715827883) (g := 5) (e := (715827883 - 1) / 331) (k := 55) (by decide) (by decide +kernel)
private theorem pr_825753601 : Nat.Prime 825753601 := by
  refine lucas_primality 825753601 ((23 : ℕ) : ZMod 825753601) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 825753601) (g := 23) (k := 55) (by decide) (by decide +kernel)
  · have e : 825753601 - 1 = ([2 ^ 19, 3 ^ 2, 5 ^ 2, 7 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 825753601) (g := 23) (e := (825753601 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 825753601) (g := 23) (e := (825753601 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 825753601) (g := 23) (e := (825753601 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 825753601) (g := 23) (e := (825753601 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
private theorem pr_1214251009 : Nat.Prime 1214251009 := by
  refine lucas_primality 1214251009 ((7 : ℕ) : ZMod 1214251009) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 1214251009) (g := 7) (k := 55) (by decide) (by decide +kernel)
  · have e : 1214251009 - 1 = ([2 ^ 21, 3 ^ 1, 193 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1214251009) (g := 7) (e := (1214251009 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1214251009) (g := 7) (e := (1214251009 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1214251009) (g := 7) (e := (1214251009 - 1) / 193) (k := 55) (by decide) (by decide +kernel)
private theorem pr_8831418697 : Nat.Prime 8831418697 := by
  refine lucas_primality 8831418697 ((15 : ℕ) : ZMod 8831418697) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 8831418697) (g := 15) (k := 55) (by decide) (by decide +kernel)
  · have e : 8831418697 - 1 = ([2 ^ 3, 3 ^ 2, 41 ^ 1, 2991673 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8831418697) (g := 15) (e := (8831418697 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8831418697) (g := 15) (e := (8831418697 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8831418697) (g := 15) (e := (8831418697 - 1) / 41) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq pr_2991673).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8831418697) (g := 15) (e := (8831418697 - 1) / 2991673) (k := 55) (by decide) (by decide +kernel)
private theorem pr_70525124609 : Nat.Prime 70525124609 := by
  refine lucas_primality 70525124609 ((3 : ℕ) : ZMod 70525124609) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 70525124609) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 70525124609 - 1 = ([2 ^ 21, 33629 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 70525124609) (g := 3) (e := (70525124609 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 70525124609) (g := 3) (e := (70525124609 - 1) / 33629) (k := 55) (by decide) (by decide +kernel)
private theorem pr_165768537521 : Nat.Prime 165768537521 := by
  refine lucas_primality 165768537521 ((3 : ℕ) : ZMod 165768537521) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 165768537521) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 165768537521 - 1 = ([2 ^ 4, 5 ^ 1, 47 ^ 1, 2887 ^ 1, 15271 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 165768537521) (g := 3) (e := (165768537521 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 165768537521) (g := 3) (e := (165768537521 - 1) / 5) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 165768537521) (g := 3) (e := (165768537521 - 1) / 47) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 165768537521) (g := 3) (e := (165768537521 - 1) / 2887) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 165768537521) (g := 3) (e := (165768537521 - 1) / 15271) (k := 55) (by decide) (by decide +kernel)
private theorem pr_231828638827 : Nat.Prime 231828638827 := by
  refine lucas_primality 231828638827 ((3 : ℕ) : ZMod 231828638827) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 231828638827) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 231828638827 - 1 = ([2 ^ 1, 3 ^ 1, 29 ^ 1, 139 ^ 1, 2273 ^ 1, 4217 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 231828638827) (g := 3) (e := (231828638827 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 231828638827) (g := 3) (e := (231828638827 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 231828638827) (g := 3) (e := (231828638827 - 1) / 29) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 231828638827) (g := 3) (e := (231828638827 - 1) / 139) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 231828638827) (g := 3) (e := (231828638827 - 1) / 2273) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 231828638827) (g := 3) (e := (231828638827 - 1) / 4217) (k := 55) (by decide) (by decide +kernel)
private theorem pr_2932031007403 : Nat.Prime 2932031007403 := by
  refine lucas_primality 2932031007403 ((3 : ℕ) : ZMod 2932031007403) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2932031007403) (g := 3) (k := 55) (by decide) (by decide +kernel)
  · have e : 2932031007403 - 1 = ([2 ^ 1, 3 ^ 1, 7 ^ 2, 43 ^ 1, 127 ^ 1, 337 ^ 1, 5419 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2932031007403) (g := 3) (e := (2932031007403 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2932031007403) (g := 3) (e := (2932031007403 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2932031007403) (g := 3) (e := (2932031007403 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2932031007403) (g := 3) (e := (2932031007403 - 1) / 43) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2932031007403) (g := 3) (e := (2932031007403 - 1) / 127) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2932031007403) (g := 3) (e := (2932031007403 - 1) / 337) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2932031007403) (g := 3) (e := (2932031007403 - 1) / 5419) (k := 55) (by decide) (by decide +kernel)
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
private theorem pr_31065037602817 : Nat.Prime 31065037602817 := by
  refine lucas_primality 31065037602817 ((5 : ℕ) : ZMod 31065037602817) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 31065037602817) (g := 5) (k := 55) (by decide) (by decide +kernel)
  · have e : 31065037602817 - 1 = ([2 ^ 19, 3 ^ 1, 7 ^ 1, 2821517 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 31065037602817) (g := 5) (e := (31065037602817 - 1) / 2) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 31065037602817) (g := 5) (e := (31065037602817 - 1) / 3) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 31065037602817) (g := 5) (e := (31065037602817 - 1) / 7) (k := 55) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq pr_2821517).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 31065037602817) (g := 5) (e := (31065037602817 - 1) / 2821517) (k := 55) (by decide) (by decide +kernel)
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

-- Section 2. Residual membership, squarefree exclusion, and cyclotomic divisibility helpers.

private theorem odd_prod_primes {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2) :
    Odd (∏ q ∈ P, q) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact ((hp x (Finset.mem_insert_self x s)).1.odd_of_ne_two
      (hp x (Finset.mem_insert_self x s)).2).mul
      (ih (fun q hq => hp q (Finset.mem_insert_of_mem hq)))

private theorem min_exp_20 {a : ℕ} {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    20 ≤ a := by
  have hodd : Odd (1565001 * ∏ q ∈ P, q) :=
    (Nat.odd_iff.mpr (by decide)).mul (odd_prod_primes hp)
  have hdvd : 2 ^ 21 ∣ 2 ^ (a + 1) * (1565001 * ∏ q ∈ P, q) := by
    rw [← mul_assoc, ← hnat]
    exact (dvd_mul_left (2 ^ 21) (2 ^ a + 1)).mul_right _
  have hpow : 2 ^ 21 ∣ 2 ^ (a + 1) :=
    (hodd.coprime_two_left.pow_left 21).dvd_of_dvd_mul_right hdvd
  have hle : 21 ≤ a + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) hpow)
  omega

private theorem force_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))) : r ∈ P := by
  rw [hnat] at hd
  rcases hr.dvd_mul.mp hd with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))).elim
    · exact (hrd hc).elim
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hpP q hq).1).mp hrq]

private theorem no_sq_lhs {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r * r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))) : False := by
  have hrP : r ∈ P := force_in_P hpP hnat hr hr2 hrd ((dvd_mul_right r r).trans hd)
  rw [hnat, ← Finset.mul_prod_erase P (fun q => q) hrP, mul_left_comm] at hd
  have h1 : r ∣ 2 ^ (a + 1) * 1565001 * ∏ q ∈ P.erase r, q :=
    Nat.dvd_of_mul_dvd_mul_left hr.pos hd
  rcases hr.dvd_mul.mp h1 with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
    · exact hrd hc
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hpP q (Finset.mem_of_mem_erase hq)).1).mp hrq
    exact (Finset.ne_of_mem_erase hq) heq.symm

private theorem seed_dvd_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ 2 ^ a + 1) : r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd ((hd.mul_right _).mul_right _)

private theorem shift_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ q + 1) :
    r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem no_sq_seed {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r * r ∣ 2 ^ a + 1) : False :=
  no_sq_lhs hpP hnat hr hr2 hrd ((hd.mul_right _).mul_right _)

private theorem no_sq_shift {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r * r ∣ q + 1) : False :=
  no_sq_lhs hpP hnat hr hr2 hrd
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem two_pow_four_p_dvd {a p : ℕ} (hp_odd : Odd p)
    (hv2 : a.factorization 2 = 2) (hp_dvd : p ∣ a) : 2 ^ (4 * p) + 1 ∣ 2 ^ a + 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hv2
  set m := ordCompl[2] a
  have hord : 4 * m = a := by
    have h := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * m = a at h
    rw [hv2] at h
    simpa using h
  have hm_odd : Odd m := Nat.odd_iff.mpr (by
    have hnot2 := Nat.not_dvd_ordCompl Nat.prime_two ha0
    omega)
  have hcop : Nat.Coprime p 4 := (hp_odd.coprime_two_right.pow_right 2)
  have hpm : p ∣ m := hcop.dvd_of_dvd_mul_left (show p ∣ 4 * m by rwa [hord])
  obtain ⟨r, hr⟩ := hpm
  have hr_odd : Odd r := by
    rw [hr] at hm_odd
    exact Odd.of_dvd_nat hm_odd ⟨p, mul_comm p r⟩
  have ha_eq : a = (4 * p) * r := by
    calc a = 4 * m := hord.symm
      _ = 4 * (p * r) := by rw [hr]
      _ = (4 * p) * r := by ring
  rw [ha_eq, pow_mul 2 (4 * p) r]
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ (4 * p)) 1 (n := r) hr_odd
  rwa [one_pow] at hd

private theorem two_pow_eight_p_dvd {a p : ℕ} (hp_odd : Odd p)
    (hv2 : a.factorization 2 = 3) (hp_dvd : p ∣ a) : 2 ^ (8 * p) + 1 ∣ 2 ^ a + 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hv2
  set m := ordCompl[2] a
  have hord : 8 * m = a := by
    have h := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * m = a at h
    rw [hv2] at h
    simpa using h
  have hm_odd : Odd m := Nat.odd_iff.mpr (by
    have hnot2 := Nat.not_dvd_ordCompl Nat.prime_two ha0
    omega)
  have hcop : Nat.Coprime p 8 := (hp_odd.coprime_two_right.pow_right 3)
  have hpm : p ∣ m := hcop.dvd_of_dvd_mul_left (show p ∣ 8 * m by rwa [hord])
  obtain ⟨r, hr⟩ := hpm
  have hr_odd : Odd r := by
    rw [hr] at hm_odd
    exact Odd.of_dvd_nat hm_odd ⟨p, mul_comm p r⟩
  have ha_eq : a = (8 * p) * r := by
    calc a = 8 * m := hord.symm
      _ = 8 * (p * r) := by rw [hr]
      _ = (8 * p) * r := by ring
  rw [ha_eq, pow_mul 2 (8 * p) r]
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ (8 * p)) 1 (n := r) hr_odd
  rwa [one_pow] at hd

-- Section 3. Four-shape exclusions at c = 3^7 * 139^2.

private theorem odd_prime_refine {a : ℕ} {P : Finset ℕ}
    (ha_odd : Odd a) (ha_pr : a.Prime)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    53 ≤ a ∧ a ∉ ({59, 73, 83} : Finset ℕ) := by
  have ha20 : 20 ≤ a := min_exp_20 hpP hnat
  have hkill (hbad : a = 23 ∨ a = 29 ∨ a = 31 ∨ a = 37 ∨ a = 41 ∨ a = 43 ∨ a = 47 ∨
      a = 59 ∨ a = 73 ∨ a = 83) : False := by
    rcases hbad with ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case | ha_case
    · subst a
      have c0 : 2796203 ∈ P := seed_dvd_in_P hpP hnat pr_2796203 (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 5419 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c2 (by decide)
    · subst a
      have c0 : 59 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c1 (by decide)
    · subst a
      have c0 : 715827883 ∈ P := seed_dvd_in_P hpP hnat pr_715827883 (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 59 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c2 (by decide)
    · subst a
      have c0 : 25781083 ∈ P := seed_dvd_in_P hpP hnat pr_25781083 (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 920753 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact no_sq_shift (r := 17) hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    · subst a
      have c0 : 8831418697 ∈ P := seed_dvd_in_P hpP hnat pr_8831418697 (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 23 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 23 c1 (by decide)
    · subst a
      have c0 : 2932031007403 ∈ P := seed_dvd_in_P hpP hnat pr_2932031007403 (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 8831418697 ∈ P := shift_in_P hpP hnat c0 pr_8831418697 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 23 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 23 c2 (by decide)
    · subst a
      have c0 : 165768537521 ∈ P := seed_dvd_in_P hpP hnat pr_165768537521 (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      exact no_sq_shift (r := 7) hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    · subst a
      have c0 : 2833 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 109 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c2 (by decide)
    · subst a
      have c0 : 1753 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      have c1 : 877 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 439 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c3 (by decide)
    · subst a
      have c0 : 499 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (dvd_refl _))
      exact no_sq_shift (r := 5) hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
  refine ⟨?_, ?_⟩
  · by_contra! hlt53
    have hcases : a = 23 ∨ a = 29 ∨ a = 31 ∨ a = 37 ∨ a = 41 ∨ a = 43 ∨ a = 47 := by
      have hmem : a ∈ ({23, 29, 31, 37, 41, 43, 47} : Finset ℕ) :=
        (by decide +kernel : ∀ x : Fin 53, 20 ≤ x.val → x.val.Prime →
          x.val ∈ ({23, 29, 31, 37, 41, 43, 47} : Finset ℕ)) ⟨a, hlt53⟩ ha20 ha_pr
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hcases with h | h | h | h | h | h | h
    · exact hkill (Or.inl h)
    · exact hkill (Or.inr (Or.inl h))
    · exact hkill (Or.inr (Or.inr (Or.inl h)))
    · exact hkill (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact hkill (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact hkill (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact hkill (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact hkill (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact hkill (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact hkill (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))

private theorem v2_eq_2_refine {a : ℕ} {P : Finset ℕ}
    (hv2 : a.factorization 2 = 2)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    92 ≤ a ∧ ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59} : Finset ℕ), ¬ p ∣ a := by
  have ha20 : 20 ≤ a := min_exp_20 hpP hnat
  have hnodvd : ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59} : Finset ℕ), ¬ p ∣ a := by
    intro p hp_in hp_dvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
    rcases hp_in with hp_mem | hp_mem | hp_mem | hp_mem | hp_mem | hp_mem | hp_mem | hp_mem | hp_mem | hp_mem
    · subst p
      have c0 : 241 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 3) (by decide) hv2 hp_dvd))
      exact no_sq_shift (r := 11) hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    · subst p
      have c0 : 61681 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 5) (by decide) hv2 hp_dvd))
      have c1 : 30841 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 2203 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c3 : 19 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 19 c3 (by decide)
    · subst p
      have c0 : 15790321 ∈ P := seed_dvd_in_P hpP hnat pr_15790321 (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 7) (by decide) hv2 hp_dvd))
      have c1 : 1361 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 227 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c3 : 19 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 19 c3 (by decide)
    · subst p
      have c0 : 353 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 11) (by decide) hv2 hp_dvd))
      have c1 : 59 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c2 (by decide)
    · subst p
      have c0 : 858001 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 13) (by decide) hv2 hp_dvd))
      have c1 : 19 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 19 c1 (by decide)
    · subst p
      exact no_sq_seed (r := 17) hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 17) (by decide) hv2 hp_dvd))
    · subst p
      have c0 : 1217 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 19) (by decide) hv2 hp_dvd))
      have c1 : 29 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c2 (by decide)
    · subst p
      have c0 : 59393 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 29) (by decide) hv2 hp_dvd))
      have c1 : 19 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 19 c1 (by decide)
    · subst p
      have c0 : 290657 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 31) (by decide) hv2 hp_dvd))
      have c1 : 193 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 97 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact no_sq_shift (r := 7) hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    · subst p
      have c0 : 1889 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_four_p_dvd (p := 59) (by decide) hv2 hp_dvd))
      have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c1 (by decide)
  refine ⟨?_, hnodvd⟩
  by_contra! hlt92
  set m := ordCompl[2] a
  have hord : 4 * m = a := by
    have h := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * m = a at h
    rw [hv2] at h
    simpa using h
  have hm_lt : m < 23 := by omega
  have hm_ge : 5 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by
    have hnot2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
    omega
  have hex : ∃ p ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), p ∣ m :=
    (by decide +kernel : ∀ x : Fin 23, 5 ≤ x.val → x.val % 2 = 1 →
      ∃ p ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), p ∣ x.val) ⟨m, hm_lt⟩ hm_ge hm_odd
  obtain ⟨p, hp_s, hpm⟩ := hex
  have hp_in : p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_s ⊢
    tauto
  exact hnodvd p hp_in (hord ▸ dvd_mul_of_dvd_right hpm 4)

private theorem v2_eq_3_refine {a : ℕ} {P : Finset ℕ}
    (hv2 : a.factorization 2 = 3)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    40 ≤ a ∧ ∀ p ∈ ({3, 7, 11, 17, 29, 31} : Finset ℕ), ¬ p ∣ a := by
  have ha20 : 20 ≤ a := min_exp_20 hpP hnat
  have hnodvd : ∀ p ∈ ({3, 7, 11, 17, 29, 31} : Finset ℕ), ¬ p ∣ a := by
    intro p hp_in hp_dvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
    rcases hp_in with hp_mem | hp_mem | hp_mem | hp_mem | hp_mem | hp_mem
    · subst p
      have c0 : 97 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_eight_p_dvd (p := 3) (by decide) hv2 hp_dvd))
      exact no_sq_shift (r := 7) hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    · subst p
      have c0 : 5153 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_eight_p_dvd (p := 7) (by decide) hv2 hp_dvd))
      have c1 : 859 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c2 (by decide)
    · subst p
      have c0 : 229153 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_eight_p_dvd (p := 11) (by decide) hv2 hp_dvd))
      have c1 : 114577 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 59 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c3 (by decide)
    · subst p
      have c0 : 383521 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_eight_p_dvd (p := 17) (by decide) hv2 hp_dvd))
      have c1 : 113 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 19 c2 (by decide)
    · subst p
      have c0 : 929 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_eight_p_dvd (p := 29) (by decide) hv2 hp_dvd))
      have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c1 (by decide)
    · subst p
      have c0 : 8929 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by decide) ((Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)).trans (two_pow_eight_p_dvd (p := 31) (by decide) hv2 hp_dvd))
      have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
      exact hinel 5 c1 (by decide)
  refine ⟨?_, hnodvd⟩
  by_contra! hlt40
  set m := ordCompl[2] a
  have hord : 8 * m = a := by
    have h := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2 ^ a.factorization 2 * m = a at h
    rw [hv2] at h
    simpa using h
  have hm_odd : m % 2 = 1 := by
    have hnot2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
    omega
  have hm3 : m = 3 := by omega
  exact hnodvd 3 (by decide) (by omega)

private theorem fermat_refine {a : ℕ} {P : Finset ℕ}
    (ha_eq : a = 2 ^ a.factorization 2)
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    a.factorization 2 ∉ ({15, 16, 17, 18, 19, 21, 23, 30} : Finset ℕ) := by
  set h := a.factorization 2
  intro hh_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
  rcases hh_in with hh_mem | hh_mem | hh_mem | hh_mem | hh_mem | hh_mem | hh_mem | hh_mem
  · rw [hh_mem] at ha_eq
    have hd0 : 1214251009 ∣ 2 ^ (2 ^ 15) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 1214251009 ∈ P := seed_dvd_in_P hpP hnat pr_1214251009 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · rw [hh_mem] at ha_eq
    have hd0 : 825753601 ∣ 2 ^ (2 ^ 16) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 825753601 ∈ P := seed_dvd_in_P hpP hnat pr_825753601 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 113 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c2 (by decide)
  · rw [hh_mem] at ha_eq
    have hd0 : 31065037602817 ∣ 2 ^ (2 ^ 17) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 31065037602817 ∈ P := seed_dvd_in_P hpP hnat pr_31065037602817 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 231828638827 ∈ P := shift_in_P hpP hnat c0 pr_231828638827 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 23 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 23 c2 (by decide)
  · rw [hh_mem] at ha_eq
    have hd0 : 13631489 ∣ 2 ^ (2 ^ 18) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 13631489 ∈ P := seed_dvd_in_P hpP hnat pr_13631489 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · rw [hh_mem] at ha_eq
    have hd0 : 70525124609 ∣ 2 ^ (2 ^ 19) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 70525124609 ∈ P := seed_dvd_in_P hpP hnat pr_70525124609 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c1 (by decide)
  · rw [hh_mem] at ha_eq
    have hd0 : 4485296422913 ∣ 2 ^ (2 ^ 21) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 4485296422913 ∈ P := seed_dvd_in_P hpP hnat pr_4485296422913 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 10487 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c2 (by decide)
  · rw [hh_mem] at ha_eq
    have hd0 : 167772161 ∣ 2 ^ (2 ^ 23) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 167772161 ∈ P := seed_dvd_in_P hpP hnat pr_167772161 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 27962027 ∈ P := shift_in_P hpP hnat c0 pr_27962027 (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 7541 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c3 : 419 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c4 : 5 ∈ P := shift_in_P hpP hnat c3 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 5 c4 (by decide)
  · rw [hh_mem] at ha_eq
    have hd0 : 640126220763137 ∣ 2 ^ (2 ^ 30) + 1 := fermat_dvd_of_iterSqMod (by decide +kernel)
    have c0 : 640126220763137 ∈ P := seed_dvd_in_P hpP hnat pr_640126220763137 (by decide) (by decide) (ha_eq.symm ▸ hd0)
    have c1 : 37 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel))
    exact hinel 19 c2 (by decide)

-- Section 4. Sub-hypotheses and main reduction theorem.

/-- Surviving odd prime binary exponents (`53 ≤ a`, `a ∉ {59, 73, 83}`) at `c = 3^7 * 139^2`. -/
def H1 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    Odd a ∧ a.Prime ∧ 53 ≤ a ∧ a ∉ ({59, 73, 83} : Finset ℕ) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving height-2 and height-3 even binary exponents (`3 ∤ a` and cyclotomic prime exclusions) at `c = 3^7 * 139^2`. -/
def H2 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ((a.factorization 2 = 2 ∧ 92 ≤ a ∧ ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59} : Finset ℕ), ¬ p ∣ a) ∨
     (a.factorization 2 = 3 ∧ 40 ≤ a ∧ ∀ p ∈ ({3, 7, 11, 17, 29, 31} : Finset ℕ), ¬ p ∣ a)) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving pure-power-of-two Fermat binary exponents (`14 ≤ h`, `h ∉ {15, 16, 17, 18, 19, 21, 23, 30}`) at `c = 3^7 * 139^2`. -/
def H3 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    14 ≤ a.factorization 2 ∧ a = 2 ^ a.factorization 2 ∧
    a.factorization 2 ∉ ({15, 16, 17, 18, 19, 21, 23, 30} : Finset ℕ) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10.H1 := by
  intro h1 h2 h3
  refine (h1.union (h2.union h3)).subset ?_
  rintro a ⟨hshape, ha5, S, hScard, hSsub, hpS, E⟩
  obtain ⟨hpr, hout, heq⟩ := Core42255027.balance_of_test (by omega : 0 < a) hpS E
  have hp_core : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := fun q h => by
    have hh := hout q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact ⟨(hpr q h).1, (hpr q h).2, hh⟩
  obtain ⟨_, _, hrest, hnat, _, _⟩ := Core3139Seed.residual (by omega : 0 < a) hp_core heq
  set P := S \ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
  have hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hrest q h).1, (hrest q h).2.1⟩
  have hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ) := fun q h => by
    obtain ⟨_, _, h3', h139', hF⟩ := hrest q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hF ⊢
    tauto
  rcases hshape with ⟨ha_odd, ha_pr⟩ | hv2_2 | hv2_3 | ⟨hh14, ha_pow⟩
  · obtain ⟨ha53, hnot⟩ := odd_prime_refine ha_odd ha_pr hpP hinel hnat
    exact Or.inl ⟨ha_odd, ha_pr, ha53, hnot, S, hScard, hSsub, hpS, E⟩
  · obtain ⟨ha92, hnodvd⟩ := v2_eq_2_refine hv2_2 hpP hinel hnat
    exact Or.inr (Or.inl ⟨Or.inl ⟨hv2_2, ha92, hnodvd⟩, S, hScard, hSsub, hpS, E⟩)
  · obtain ⟨ha40, hnodvd⟩ := v2_eq_3_refine hv2_3 hpP hinel hnat
    exact Or.inr (Or.inl ⟨Or.inr ⟨hv2_3, ha40, hnodvd⟩, S, hScard, hSsub, hpS, E⟩)
  · have hnot := fermat_refine ha_pow hpP hinel hnat
    exact Or.inr (Or.inr ⟨hh14, ha_pow, hnot, S, hScard, hSsub, hpS, E⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1
